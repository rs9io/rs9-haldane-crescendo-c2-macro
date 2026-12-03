#!/usr/bin/env python3
"""
Fast prototype: Variational optimization of a 1-site W-symmetric (w_arr = [1..1]!),
U(1)-conserving, R_x spin-flip symmetric spin-1 MPS of bond dimension chi = 20 or 24
for arbitrary anisotropy D in [-0.100, +0.150]!

Exact symmetry constraints built into the parameterization (0 rounding violation!):
  1. Bond basis carries half-integer S^z charges m_j in {-5/2, -3/2, -1/2, +1/2, +3/2, +5/2}
     represented by integer h_j = m_j - 1/2 in {-3, -2, -1, 0, 1, 2} (matching MPSBlockCheckers!).
     Specifically:
       - A[0] (S^z = +1) maps h -> h + 1
       - A[1] (S^z =  0) maps h -> h
       - A[2] (S^z = -1) maps h -> h - 1
  2. Exact W = I symmetry (`w_arr = [1,...,1]`):
       - A[1] = A[1]^T   (symmetric in each charge sector!)
       - A[2] = -A[0]^T  (so T = sum_s A[s] kron A[s] is LITERALLY symmetric T^T = T!)
  3. Exact R_x spin-flip symmetry (`flip_arr`, `sgn_arr`, `G = diag(sgn) * P_flip`):
       - Pairs each state of charge m with its partner of charge -m (h' = -1 - h)
       - sgn = +1 on m = +1/2, -3/2, +5/2 and -1 on m = -1/2, +3/2, -5/2 (alternating!)
       - Enforces G A[1] G = -A[1] and G A[0] G = -A[2] (Wait: check signs with MPSBlockCheckers!)

Check MPSBlockCheckers.lean exact sign convention:
  In MPSBlockCheckers (OpenAI chi=26):
    A[0] (s=+1): maps d -> d + 2 (so h -> h + 1).
    A[1] (s= 0): maps d -> d.
    A[2] (s=-1): maps d -> d - 2 (so h -> h - 1).
    A[1] W = W A[1]^T, A[0] W = -W A[2]^T.
    And spin-flip G: G A[1] G = -A[1], G A[0] G = A[2] (or -A[2]) -> let's verify!
"""
import os
os.environ["OMP_NUM_THREADS"] = "4"
os.environ["OPENBLAS_NUM_THREADS"] = "4"
os.environ["MKL_NUM_THREADS"] = "4"

import json
import math
import time
from pathlib import Path
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parent.parent


def check_openai_g_signs():
    """Verify exact G A[s] G sign conventions on OpenAI chi=26 tensor!"""
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        "m05", str(Path(__file__).resolve().parents[2] / "rs9-haldane-crescendo-n14-gpu/scripts/05_build_mps_l48_cert.py")
    )
    m05 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m05)
    A = np.array(m05.build_openai_chi26_array(), dtype=float)
    w = np.array([480, 960, 480, 960, 480, 960, 480, 960, 40, 240, 480, 320, 40, 240, 480, 320, 40, 240, 480, 320, 1, 10, 40, 80, 80, 32], dtype=float)
    flip = [1, 0, 3, 2, 5, 4, 7, 6, 11, 10, 9, 8, 15, 14, 13, 12, 19, 18, 17, 16, 25, 24, 23, 22, 21, 20]
    sgn = np.array([1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1], dtype=float)
    # Symmetrized A_sym = W^{-1/2} A W^{1/2} has W_sym = I!
    sq = np.sqrt(w); isq = 1.0 / sq
    As = np.array([isq[:, None] * A[s] * sq[None, :] for s in range(3)])
    print("Check W=I symmetry on rescaled OpenAI chi=26:")
    print("  ||As[1] - As[1]^T|| =", np.max(np.abs(As[1] - As[1].T)))
    print("  ||As[0] + As[2]^T|| =", np.max(np.abs(As[0] + As[2].T)))
    G = np.zeros((26, 26))
    for i in range(26):
        G[i, flip[i]] = sgn[i]
    print("  ||G As[1] G + As[1]|| =", np.max(np.abs(G @ As[1] @ G + As[1])))
    print("  ||G As[1] G - As[1]|| =", np.max(np.abs(G @ As[1] @ G - As[1])))
    print("  ||G As[0] G + As[2]|| =", np.max(np.abs(G @ As[0] @ G + As[2])))
    print("  ||G As[0] G - As[2]|| =", np.max(np.abs(G @ As[0] @ G - As[2])))
    return As, flip, sgn


class WSymmMPSModel:
    """
    Exact U(1) + W=I + R_x symmetric MPS family parameterized by free real parameters!
    Uses charge structure (n_half, n_3half, n_5half):
      e.g. OpenAI chi=26 has n_half=4 (8 states), n_3half=3 (12 states? wait: 4+4+4=12), n_5half=1 (6 states) -> total 26!
      In general: pairs of (+h_pos, -h_pos) shells!
        h_arr values: 0 (+1/2), -1 (-1/2), 1 (+3/2), -2 (-3/2), 2 (+5/2), -3 (-5/2)
      Counts: c0 copies of (0, -1), c1 copies of (1, -2), c2 copies of (2, -3).
      Wait: in OpenAI chi=26:
        h= 0: 4+3+1 = 8 states, h=-1: 8 states (16 states of |m|=1/2)
        h= 1: 3+1 = 4 states,   h=-2: 4 states ( 8 states of |m|=3/2)
        h= 2: 1 state,          h=-3: 1 state  ( 2 states of |m|=5/2)
      Total = 16 + 8 + 2 = 26!
      For chi = 22: (7, 3, 1) -> 14 + 6 + 2 = 22!
      For chi = 20: (6, 3, 1) -> 12 + 6 + 2 = 20!
      For chi = 24: (7, 4, 1) -> 14 + 8 + 2 = 24!
    """
    def __init__(self, counts=(6, 3, 1)):
        # counts = (n_m05, n_m15, n_m25): number of states at m=+1/2 (h=0), m=+3/2 (h=1), m=+5/2 (h=2)
        self.counts = counts
        h_arr = []
        flip_arr = []
        sgn_arr = []
        # Add pairs (m = +k+1/2, m = -k-1/2) with h = k and h = -1-k, flip = partner, sgn = (+1, -1)
        # Wait: check whether G^2 = -I or +I on OpenAI chi=26!
        idx = 0
        for h_pos, cnt in enumerate(counts):
            h_neg = -1 - h_pos
            for _ in range(cnt):
                h_arr.extend([h_neg, h_pos])
                flip_arr.extend([idx + 1, idx])
                sgn_arr.extend([1, -1])  # Matches OpenAI: h=-1 gets +1, h=0 gets -1! Wait: check G^2 = -I!
                idx += 2
        self.chi = idx
        self.h_arr = h_arr
        self.flip_arr = flip_arr
        self.sgn_arr = sgn_arr
        self.G = np.zeros((self.chi, self.chi))
        for i in range(self.chi):
            self.G[i, flip_arr[i]] = sgn_arr[i]

        # Build independent basis for:
        #   A[1]: A[1][i,j] nonzero only if h[i]==h[j], A[1] = A[1]^T, G A[1] G^T = -A[1]
        #   A[0]: A[0][i,j] nonzero only if h[j]==h[i]+1, and A[2] = -A[0]^T, and G A[0] G^T = ±A[2]!
        # Let's construct exact orthonormal parameter basis by projecting onto the symmetry subspace!
        self.basis_A1 = self._build_A1_basis()
        self.basis_A0 = self._build_A0_basis()
        self.n_params = len(self.basis_A1) + len(self.basis_A0)

    def _build_A1_basis(self):
        # Free symmetric blocks on h >= 0; partner block on h < 0 is determined by G A[1] G^{-1} = -A[1]!
        # Note G^T = -G (since G[i, flip[i]] = sgn[i] and sgn[flip[i]] = -sgn[i] -> G^2 = -I, G^{-1} = -G = G^T!).
        # Wait: let's check G^2 = -I => G A G^{-1} = -G A G = G A G^T!
        basis = []
        pos_by_h = {}
        for i, h in enumerate(self.h_arr):
            if h >= 0:
                pos_by_h.setdefault(h, []).append(i)
        for h, idxs in sorted(pos_by_h.items()):
            for a_i, i in enumerate(idxs):
                for b_i in range(a_i, len(idxs)):
                    j = idxs[b_i]
                    M = np.zeros((self.chi, self.chi))
                    M[i, j] = 1.0
                    M[j, i] = 1.0
                    # Add partner so G M G^T = -M  =>  M_partner = -G M G^T
                    M_full = M - self.G @ M @ self.G.T
                    if np.linalg.norm(M_full) > 1e-12:
                        basis.append(M_full / np.linalg.norm(M_full))
        return np.array(basis)

    def _build_A0_basis(self):
        # A[0][i, j] nonzero iff h[j] == h[i] + 1.
        # Symmetry requires:
        #   A[2] = -A[0]^T   AND   G A[0] G^T = -A[2] = +A[0]^T (check sign against OpenAI!)
        # Wait: if G A[0] G^T = A[0]^T, project every unit E_{ij} (h[j]=h[i]+1) via M + G M^T G^T!
        cands = []
        for i in range(self.chi):
            for j in range(self.chi):
                if self.h_arr[j] == self.h_arr[i] + 1:
                    E = np.zeros((self.chi, self.chi))
                    E[i, j] = 1.0
                    # Check G E^T G^T has h[flip(j)] -> h[flip(i)]:
                    # h[flip(i)] = -1 - h[i], h[flip(j)] = -1 - (h[i]+1) = h[flip(i)] - 1 -> so flip(j) -> flip(i) is +1!
                    M = E + self.G @ E.T @ self.G.T
                    v = M.ravel()
                    # Gram-Schmidt deduplication
                    for u in cands:
                        v = v - np.dot(v, u) * u
                    nrm = np.linalg.norm(v)
                    if nrm > 1e-10:
                        cands.append(v / nrm)
        return np.array([v.reshape(self.chi, self.chi) for v in cands])

    def unpack(self, theta: np.ndarray):
        n1 = len(self.basis_A1)
        A1 = np.tensordot(theta[:n1], self.basis_A1, axes=(0, 0))
        A0 = np.tensordot(theta[n1:], self.basis_A0, axes=(0, 0))
        A2 = -A0.T
        return np.array([A0, A1, A2])

    def energy_and_grad_inf(self, theta: np.ndarray, D: float):
        """Exact thermodynamic-limit energy e(theta) = <v0 | B | v0> / <v0 | T^2 | v0>
        using symmetric dominant eigenvector v0 of T (since T is literally real symmetric!)."""
        A = self.unpack(theta)
        chi = self.chi
        # Apply T(X) = sum_s A[s]^T X A[s] via dense T on delta_h = 0 block (dim = sum_h d_h^2)!
        # Actually chi <= 26 -> even full delta_h=0 block has dim <= 160 -> eigh takes 0.4ms!
        h_groups = {}
        for i, h in enumerate(self.h_arr):
            h_groups.setdefault(h, []).append(i)
        pairs = [(i, j) for h, idxs in sorted(h_groups.items()) for i in idxs for j in idxs]
        d0 = len(pairs)
        T0 = np.zeros((d0, d0))
        for s in range(3):
            As = A[s]
            # T_{(i,j),(k,l)} = As[i,k] * As[j,l]
            # Wait: construct vectorized!
            pi = np.array([p[0] for p in pairs])
            pj = np.array([p[1] for p in pairs])
            T0 += As[np.ix_(pi, pi)] * As[np.ix_(pj, pj)]
        T0 = 0.5 * (T0 + T0.T)
        evs, vecs = eigh(T0)
        idx_max = int(np.argmax(evs))
        lam0 = float(evs[idx_max])
        v0_vec = vecs[:, idx_max]
        V0 = np.zeros((chi, chi))
        for k, (i, j) in enumerate(pairs):
            V0[i, j] = v0_vec[k]
        # Compute <V0 | B_unshifted(D) | V0> / lam0^2!
        P = [[A[s] @ A[t] for t in range(3)] for s in range(3)]
        m_sz = [1.0, 0.0, -1.0]
        num = 0.0
        for s in range(3):
            for t in range(3):
                c_st = m_sz[s] * m_sz[t] + 0.5 * D * (m_sz[s] ** 2 + m_sz[t] ** 2)
                if c_st != 0.0:
                    Pst = P[s][t]
                    num += c_st * float(np.sum(V0 * (Pst.T @ V0 @ Pst)))
        for (s, t, sp, tp) in [(0, 1, 1, 0), (1, 2, 2, 1), (0, 2, 1, 1), (1, 1, 2, 0)]:
            num += 2.0 * float(np.sum(V0 * (P[s][t].T @ V0 @ P[sp][tp])))
        return num / (lam0 * lam0), evs


def main():
    As26, flip26, sgn26 = check_openai_g_signs()
    # Verify exact G^2 on OpenAI chi=26:
    G26 = np.zeros((26, 26))
    for i in range(26): G26[i, flip26[i]] = sgn26[i]
    print("G26 @ G26 == -I?", np.allclose(G26 @ G26, -np.eye(26)))
    print("G26 @ As26[0] @ G26.T == -As26[2]?", np.allclose(G26 @ As26[0] @ G26.T, -As26[2]))
    print("G26 @ As26[0] @ G26.T == +As26[2]?", np.allclose(G26 @ As26[0] @ G26.T, +As26[2]))
    print("G26 @ As26[1] @ G26.T == -As26[1]?", np.allclose(G26 @ As26[1] @ G26.T, -As26[1]))

    # Test model at chi=20 (6,3,1) and chi=24 (7,4,1) initialized from perturbed OpenAI / random
    for counts in [(6, 3, 1), (7, 4, 1)]:
        mod = WSymmMPSModel(counts)
        print(f"\nModel counts={counts} -> chi={mod.chi}, n_params={mod.n_params} (A1={len(mod.basis_A1)}, A0={len(mod.basis_A0)})")


if __name__ == "__main__":
    main()
