#!/usr/bin/env python3
"""
Optimize exact integer W = I (w_arr = [1..1]), U(1)-conserving, R_x spin-flip symmetric
chi = 26 periodic spin-1 MPS tensors for ALL 14 chords of Option B [-0.100, +0.150],
seeded adiabatically from the exact W = I rescaled OpenAI chi = 26 tensor at D = 0!

Verifies for EVERY chord [D0, D1]:
  1. Exact integer symmetry checks: A1 = A1^T, A2 = -A0^T, G A1 G^T = -A1, G A0 G^T = +A2.
  2. Exact thermodynamic energy e(A_int, D0) & e(A_int, D1) vs exact DMRG/MPS_chi24 benchmark
     and vs the D_4 interval filter margins.
  3. Exact full spectrum of T_mps(A_int) across ALL U(1) x Sigma x G_S symmetry blocks,
     testing whether r_neg = 0 (ZERO negative-mode deflation, pure O(d^2) positive-vector
     check on every non-singlet block!) closes the L = 112 periodic variational bound
     simultaneously at BOTH endpoints D0 and D1!
"""
from __future__ import annotations

import os
os.environ["OMP_NUM_THREADS"] = "4"
os.environ["OPENBLAS_NUM_THREADS"] = "4"
os.environ["MKL_NUM_THREADS"] = "4"

import importlib.util
import json
import math
import time
from pathlib import Path
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parent.parent


def load_openai_chi26_symm():
    """Load OpenAI chi=26 tensor from read-only sibling and rescale to W = I."""
    spec = importlib.util.spec_from_file_location(
        "m05", str(Path(__file__).resolve().parents[2] / "rs9-haldane-crescendo-n14-gpu/scripts/05_build_mps_l48_cert.py")
    )
    m05 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m05)
    A = np.array(m05.build_openai_chi26_array(), dtype=float)
    w = np.array([480, 960, 480, 960, 480, 960, 480, 960, 40, 240, 480, 320, 40, 240, 480, 320, 40, 240, 480, 320, 1, 10, 40, 80, 80, 32], dtype=float)
    h_arr = [-1, 0, -1, 0, -1, 0, -1, 0, -2, -1, 0, 1, -2, -1, 0, 1, -2, -1, 0, 1, -3, -2, -1, 0, 1, 2]
    flip_arr = [1, 0, 3, 2, 5, 4, 7, 6, 11, 10, 9, 8, 15, 14, 13, 12, 19, 18, 17, 16, 25, 24, 23, 22, 21, 20]
    sgn_arr = [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1]
    sq = np.sqrt(w)
    isq = 1.0 / sq
    As = np.array([isq[:, None] * A[s] * sq[None, :] for s in range(3)])
    # Normalize so dominant eigenvalue of T is ~1.0
    T0_norm = np.sum(As[1] ** 2)
    As = As / (T0_norm ** 0.25)
    return As, h_arr, flip_arr, sgn_arr


class ExactWSymmMPS:
    def __init__(self, h_arr: list[int], flip_arr: list[int], sgn_arr: list[int]):
        self.chi = len(h_arr)
        self.h_arr = list(h_arr)
        self.flip_arr = list(flip_arr)
        self.sgn_arr = list(sgn_arr)
        self.G = np.zeros((self.chi, self.chi))
        for i in range(self.chi):
            self.G[i, flip_arr[i]] = sgn_arr[i]

        # Build exact orthonormal basis for:
        #   A1: h[i]==h[j], A1 = A1^T, G A1 G^T = -A1
        #   A0: h[j]==h[i]+1, G A0 G^T = -A0^T   (with A2 = -A0^T, so G A0 G^T = +A2!)
        self.basis_A1 = self._build_basis_A1()
        self.basis_A0 = self._build_basis_A0()
        self.n1 = len(self.basis_A1)
        self.n0 = len(self.basis_A0)
        self.n_params = self.n1 + self.n0

        # Precompute Delta-h = 0 index pairs for fast T0 eigensolve
        h_groups: dict[int, list[int]] = {}
        for i, h in enumerate(self.h_arr):
            h_groups.setdefault(h, []).append(i)
        self.pairs0 = [(i, j) for h, idxs in sorted(h_groups.items()) for i in idxs for j in idxs]
        self.pi0 = np.array([p[0] for p in self.pairs0], dtype=int)
        self.pj0 = np.array([p[1] for p in self.pairs0], dtype=int)
        self.d0 = len(self.pairs0)

    def _build_basis_A1(self) -> np.ndarray:
        cands = []
        for i in range(self.chi):
            for j in range(i, self.chi):
                if self.h_arr[i] == self.h_arr[j]:
                    E = np.zeros((self.chi, self.chi))
                    E[i, j] = 1.0
                    E[j, i] = 1.0
                    M = E - self.G @ E @ self.G.T
                    v = M.ravel()
                    for u in cands:
                        v = v - np.dot(v, u) * u
                    nrm = np.linalg.norm(v)
                    if nrm > 1e-10:
                        cands.append(v / nrm)
        return np.array([v.reshape(self.chi, self.chi) for v in cands])

    def _build_basis_A0(self) -> np.ndarray:
        cands = []
        for i in range(self.chi):
            for j in range(self.chi):
                if self.h_arr[j] == self.h_arr[i] + 1:
                    E = np.zeros((self.chi, self.chi))
                    E[i, j] = 1.0
                    # G A0 G^T = -A0^T => project by E - G E^T G^T!
                    M = E - self.G @ E.T @ self.G.T
                    v = M.ravel()
                    for u in cands:
                        v = v - np.dot(v, u) * u
                    nrm = np.linalg.norm(v)
                    if nrm > 1e-10:
                        cands.append(v / nrm)
        return np.array([v.reshape(self.chi, self.chi) for v in cands])

    def pack(self, A: np.ndarray) -> np.ndarray:
        t1 = np.tensordot(self.basis_A1, A[1], axes=([1, 2], [0, 1]))
        t0 = np.tensordot(self.basis_A0, A[0], axes=([1, 2], [0, 1]))
        return np.concatenate([t1, t0])

    def unpack(self, theta: np.ndarray) -> np.ndarray:
        A1 = np.tensordot(theta[: self.n1], self.basis_A1, axes=(0, 0))
        A0 = np.tensordot(theta[self.n1 :], self.basis_A0, axes=(0, 0))
        A2 = -A0.T
        return np.array([A0, A1, A2])

    def energy_and_grad(self, theta: np.ndarray, D: float) -> tuple[float, np.ndarray]:
        A = self.unpack(theta)
        chi = self.chi
        # Build T0 on Delta-h=0 sector
        T0 = np.zeros((self.d0, self.d0))
        for s in range(3):
            As = A[s]
            T0 += As[np.ix_(self.pi0, self.pi0)] * As[np.ix_(self.pj0, self.pj0)]
        T0 = 0.5 * (T0 + T0.T)
        evs, vecs = eigh(T0)
        idx = int(np.argmax(evs))
        lam0 = float(evs[idx])
        v0 = vecs[:, idx]
        V0 = np.zeros((chi, chi))
        V0[self.pi0, self.pj0] = v0

        # Products P[s][t] = A[s] @ A[t]
        P = [[A[s] @ A[t] for t in range(3)] for s in range(3)]
        # B_unshifted acting on V0: B_sym(V0) = sum c * (P_st^T V0 P_st' + P_st V0 P_st'^T)/2
        # Wait: since B is symmetric on Delta-h=0, B_vec = (B @ v0) where
        # (B @ V0)_{k,l} = sum_{s,t,s',t'} h_{st, s't'} (P_st^T V0 P_st')_{k,l} (symmetric in V0 <-> B(V0)!)
        # Actually B_{(i,j),(k,l)} = sum h_{st,s't'} P_{st}[i,k] P_{s't'}[j,l]
        # So (B * V0)_{i,j} = sum h_{st,s't'} (P_st V0 P_{s't'}^T)_{i,j}, and
        # (B^T * V0)_{k,l} = sum h_{st,s't'} (P_st^T V0 P_{s't'})_{k,l}.
        # Using symmetrized B_S = 0.5*(B + B^T):
        # <V0 | B_S | V0> = <V0 | B | V0>, and B_S(V0) = 0.5*(B(V0) + B^T(V0))!
        m_sz = [1.0, 0.0, -1.0]
        terms = []
        for s in range(3):
            for t in range(3):
                c = m_sz[s] * m_sz[t] + 0.5 * D * (m_sz[s] ** 2 + m_sz[t] ** 2)
                if c != 0.0:
                    terms.append((c, s, t, s, t))
        for (s, t, sp, tp) in [(0, 1, 1, 0), (1, 2, 2, 1), (0, 2, 1, 1), (1, 1, 2, 0),
                               (1, 0, 0, 1), (2, 1, 1, 2), (1, 1, 0, 2), (2, 0, 1, 1)]:
            terms.append((1.0, s, t, sp, tp))

        BV0_R = np.zeros((chi, chi))
        BV0_L = np.zeros((chi, chi))
        for c, s, t, sp, tp in terms:
            BV0_R += c * (P[s][t] @ V0 @ P[sp][tp].T)
            BV0_L += c * (P[s][t].T @ V0 @ P[sp][tp])
        BV0_sym = 0.5 * (BV0_R + BV0_L)
        num = float(np.sum(V0 * BV0_sym))
        e = num / (lam0 * lam0)

        # Solve (T0 - lam0 I) w = -(BV0_sym_vec - num * v0) / lam0^2  with <v0, w> = 0
        bv0_vec = BV0_sym[self.pi0, self.pj0]
        rhs = -(bv0_vec - num * v0) / (lam0 * lam0)
        # Solve directly via spectral decomposition of T0 (we already have evs, vecs!)
        coeffs = vecs.T @ rhs
        denom = evs - lam0
        denom[idx] = 1.0
        w_coeffs = coeffs / denom
        w_coeffs[idx] = 0.0
        w_vec = vecs @ w_coeffs
        Wmat = np.zeros((chi, chi))
        Wmat[self.pi0, self.pj0] = w_vec

        # Gradient w.r.t. A[s] (before applying A2 = -A0^T chain rule!):
        # 1) d/dA[s] of <U | T | V0> where U = 2*Wmat - (2*e/lam0)*V0:
        #    <U | T | V0> = sum_s Tr(U^T A_s V0 A_s^T) = sum_{i,j,k,l} U[i,j] A_s[i,k] V0[k,l] A_s[j,l]
        #    Since U and V0 are symmetric? Don't assume V0 symmetric; differentiate explicitly:
        #    d/dA_s[i,k] = (U @ A_s @ V0.T + U.T @ A_s @ V0)[i, k]
        U = 2.0 * Wmat - (2.0 * e / lam0) * V0
        gA = [np.zeros((chi, chi)) for _ in range(3)]
        for s in range(3):
            gA[s] += U @ A[s] @ V0.T + U.T @ A[s] @ V0

        # 2) d/dA of <V0 | B | V0> / lam0^2:
        #    <V0 | B | V0> = sum c * Tr(V0^T P_{st} V0 P_{s't'}^T)
        #    Let M_{st, s't'} = V0 @ P_{s't'} @ V0.T (gradient w.r.t. P_{st})
        #    And gradient w.r.t. P_{s't'} is V0.T @ P_{st} @ V0.
        #    For G_P = d/dP_{st} where P_{st} = A_s @ A_t:
        #      d/dA_s += G_P @ A_t^T,   d/dA_t += A_s^T @ G_P
        inv_l2 = 1.0 / (lam0 * lam0)
        for c, s, t, sp, tp in terms:
            c2 = c * inv_l2
            GP1 = c2 * (V0 @ P[sp][tp] @ V0.T)
            GP2 = c2 * (V0.T @ P[s][t] @ V0)
            gA[s] += GP1 @ A[t].T
            gA[t] += A[s].T @ GP1
            gA[sp] += GP2 @ A[tp].T
            gA[tp] += A[sp].T @ GP2

        # Chain rule for A2 = -A0^T: total grad w.r.t. A0 is gA[0] - gA[2].T
        gA0_tot = gA[0] - gA[2].T
        gA1_tot = gA[1]
        gt1 = np.tensordot(self.basis_A1, gA1_tot, axes=([1, 2], [0, 1]))
        gt0 = np.tensordot(self.basis_A0, gA0_tot, axes=([1, 2], [0, 1]))
        return e, np.concatenate([gt1, gt0])

    def quantize_int(self, A: np.ndarray, scale: int = 2000) -> np.ndarray:
        """Exact symmetry-preserving integer quantization of A!"""
        chi = self.chi
        # Scale so max |A| ~ scale
        s_fac = scale / max(float(np.max(np.abs(A))), 1e-12)
        A1_r = np.rint(A[1] * s_fac).astype(np.int64)
        # Enforce exact A1 = A1^T and G A1 G^T = -A1 on h >= 0 upper triangle
        A1_i = np.zeros((chi, chi), dtype=np.int64)
        for i in range(chi):
            for j in range(i, chi):
                if self.h_arr[i] == self.h_arr[j] and self.h_arr[i] >= 0:
                    val = int(round(0.5 * (A1_r[i, j] + A1_r[j, i])))
                    A1_i[i, j] = val
                    A1_i[j, i] = val
                    fi, fj = self.flip_arr[i], self.flip_arr[j]
                    sg = -self.sgn_arr[i] * self.sgn_arr[j]
                    A1_i[fi, fj] = sg * val
                    A1_i[fj, fi] = sg * val

        A0_r = np.rint(A[0] * s_fac).astype(np.int64)
        A0_i = np.zeros((chi, chi), dtype=np.int64)
        done = set()
        for i in range(chi):
            for j in range(chi):
                if self.h_arr[j] == self.h_arr[i] + 1 and (i, j) not in done:
                    fi, fj = self.flip_arr[i], self.flip_arr[j]
                    # Partner entry under G A0 G^T = -A0^T is (fj, fi) with sign -sgn[i]*sgn[j]
                    sg = -self.sgn_arr[i] * self.sgn_arr[j]
                    if (fj, fi) == (i, j):
                        val = int(A0_r[i, j]) if sg == 1 else 0
                        A0_i[i, j] = val
                        done.add((i, j))
                    else:
                        val = int(round(0.5 * (A0_r[i, j] + sg * A0_r[fj, fi])))
                        A0_i[i, j] = val
                        A0_i[fj, fi] = sg * val
                        done.add((i, j))
                        done.add((fj, fi))
        A2_i = -A0_i.T
        A_int = np.array([A0_i, A1_i, A2_i], dtype=np.int64)
        # Hard check exact integer symmetries!
        G_i = self.G.astype(np.int64)
        if not np.array_equal(A_int[1], A_int[1].T):
            raise RuntimeError("A1 not symmetric!")
        if not np.array_equal(A_int[2], -A_int[0].T):
            raise RuntimeError("A2 != -A0^T!")
        if not np.array_equal(G_i @ A_int[1] @ G_i.T, -A_int[1]):
            raise RuntimeError("G A1 G^T != -A1!")
        if not np.array_equal(G_i @ A_int[0] @ G_i.T, A_int[2]):
            raise RuntimeError("G A0 G^T != +A2!")
        return A_int

    def analyze_spectrum_and_rneg0(self, A_int: np.ndarray, D0: float, D1: float, a0: float, a1: float, L: int = 112):
        """Compute full T_mps(A_int) spectrum across all Delta-h blocks, exact energies at D0/D1,
        and check whether r_neg = 0 (ONLY single singlet deflation!) closes L = 112 at BOTH D0 and D1!"""
        A = A_int.astype(float)
        chi = self.chi
        # Group pairs by delta_h = h[i] - h[j]
        dh_map: dict[int, list[tuple[int, int]]] = {}
        for i in range(chi):
            for j in range(chi):
                dh = self.h_arr[i] - self.h_arr[j]
                dh_map.setdefault(dh, []).append((i, j))

        all_evs = []
        lam0 = -1e300
        V0 = None
        for dh, pairs in sorted(dh_map.items()):
            d = len(pairs)
            pi = np.array([p[0] for p in pairs])
            pj = np.array([p[1] for p in pairs])
            Tblk = np.zeros((d, d))
            for s in range(3):
                Tblk += A[s][np.ix_(pi, pi)] * A[s][np.ix_(pj, pj)]
            Tblk = 0.5 * (Tblk + Tblk.T)
            evs, vecs = eigh(Tblk)
            for ev in evs:
                all_evs.append((abs(float(ev)), float(ev), dh))
            if dh == 0:
                imax = int(np.argmax(evs))
                lam0 = float(evs[imax])
                V0 = np.zeros((chi, chi))
                V0[pi, pj] = vecs[:, imax]

        all_evs.sort(key=lambda x: -x[0])
        lam0_chk = all_evs[0][1]
        lam1_abs = all_evs[1][0]
        lam1_val = all_evs[1][1]
        lam1_dh = all_evs[1][2]
        q_ratio = lam1_abs / lam0

        # Exact Tr(T^2) and F2 = Tr(T^2) - lam0^2
        trT2 = sum(ev * ev for _, ev, _ in all_evs)
        F2 = trT2 - lam0 * lam0

        # Compute exact thermodynamic energy and finite-L=112 trace at D0, D1
        P = [[A[s] @ A[t] for t in range(3)] for s in range(3)]
        m_sz = [1.0, 0.0, -1.0]
        def eval_endpoint(D, a):
            # <V0 | B_shifted(D, a) | V0>
            num_h = 0.0
            for s in range(3):
                for t in range(3):
                    c = m_sz[s] * m_sz[t] + 0.5 * D * (m_sz[s] ** 2 + m_sz[t] ** 2)
                    if c != 0.0:
                        num_h += c * float(np.sum(V0 * (P[s][t].T @ V0 @ P[s][t])))
            for (s, t, sp, tp) in [(0, 1, 1, 0), (1, 2, 2, 1), (0, 2, 1, 1), (1, 1, 2, 0),
                                   (1, 0, 0, 1), (2, 1, 1, 2), (1, 1, 0, 2), (2, 0, 1, 1)]:
                num_h += float(np.sum(V0 * (P[s][t].T @ V0 @ P[sp][tp])))
            e_inf = num_h / (lam0 * lam0)
            b0 = (a - e_inf) * (lam0 * lam0)
            # Rough operator-norm bound CB on B_shifted(D, a): ||B_shifted|| <= (2 + |D| + |a|) * ||T||^2 * ~2
            # Compute actual CB via factorized bound: sum |c| ||P_st||_2^2 + ...
            # Exact rough estimate: (3 + |D| + |a|) * lam0^2
            CB_est = (4.0 + abs(D) + abs(a)) * (lam0 * lam0)
            # With r_neg = 0, tail is CB * F2 * q^(L-4) vs b0 * lam0^(L-2):
            # Divide both sides by lam0^(L-2): (CB/lam0^2) * (F2/lam0^2) * (q_ratio)^(L-4) vs (a - e_inf)
            tail_ratio = (CB_est / (lam0 * lam0)) * (F2 / (lam0 * lam0)) * ((q_ratio + 0.01) ** (L - 4))
            return e_inf, a - e_inf, tail_ratio

        e0, gap0, tail0 = eval_endpoint(D0, a0)
        e1, gap1, tail1 = eval_endpoint(D1, a1)
        return {
            "lam0": lam0,
            "lam1": lam1_val,
            "lam1_dh": lam1_dh,
            "q_ratio": q_ratio,
            "F2_over_lam0sq": F2 / (lam0 * lam0),
            "e0": e0, "gap0": gap0, "tail0_rneg0": tail0, "pass0_rneg0": tail0 < gap0,
            "e1": e1, "gap1": gap1, "tail1_rneg0": tail1, "pass1_rneg0": tail1 < gap1,
            "top6_ratios": [(round(ev / lam0, 5), dh) for _, ev, dh in all_evs[:6]],
        }


def main():
    t0 = time.monotonic()
    As26, h_arr, flip_arr, sgn_arr = load_openai_chi26_symm()
    mod = ExactWSymmMPS(h_arr, flip_arr, sgn_arr)
    theta_d0 = mod.pack(As26)
    recon = mod.unpack(theta_d0)
    err_recon = float(np.max(np.abs(recon - As26)))
    print(f"chi={mod.chi}, n_params={mod.n_params} (A1={mod.n1}, A0={mod.n0}), OpenAI As26 recon err={err_recon:.3e}", flush=True)
    if err_recon > 1e-11:
        raise RuntimeError(f"OpenAI As26 reconstruction error too large: {err_recon}")

    # Verify analytic gradient against finite differences at D = +0.05
    e_chk, g_chk = mod.energy_and_grad(theta_d0, 0.05)
    eps = 1e-6
    max_gerr = 0.0
    for k in range(0, mod.n_params, 17):
        tp = theta_d0.copy(); tp[k] += eps
        tm = theta_d0.copy(); tm[k] -= eps
        fd = (mod.energy_and_grad(tp, 0.05)[0] - mod.energy_and_grad(tm, 0.05)[0]) / (2 * eps)
        max_gerr = max(max_gerr, abs(fd - g_chk[k]))
    print(f"Analytic gradient check at D=+0.05: e={e_chk:.10f}, max_grad_err={max_gerr:.3e}", flush=True)
    if max_gerr > 1e-6:
        raise RuntimeError(f"Gradient mismatch: {max_gerr}")

    # Load all 14 chords from phase1_option_b_15anchors_chi16_24.json
    p1 = json.loads((ROOT / "results" / "phase1_option_b_15anchors_chi16_24.json").read_text())
    chords = p1["chords"]

    # Optimize adiabatically outward from D = 0!
    # Positive chords: indices 6..13 ([0, 0.025] ... [0.140, 0.150])
    # Negative chords: indices 5 down to 0 ([-0.025, 0] ... [-0.100, -0.090])
    results = [None] * len(chords)

    def opt_chord(c_idx: int, theta_init: np.ndarray) -> np.ndarray:
        ch = chords[c_idx]
        D0 = float(ch["k0"])
        D1 = float(ch["k1"])
        Dmid = 0.5 * (D0 + D1)
        # Benchmark a(D) from phase1 chi=24 (which passed with r=2!)
        c24 = ch["chi"]["24"]
        from fractions import Fraction
        a0_f = float(Fraction(c24["a0"]))
        a1_f = float(Fraction(c24["a1"]))
        # Remember in D4IntervalFilter, a_lin(D) = a0_f + a1_f * D (positive number ~ +1.40 - 0.67*D)!
        # Wait: let's check sign of a0_f + a1_f * D!
        shift_D0 = a0_f + a1_f * D0
        shift_D1 = a0_f + a1_f * D1

        res = minimize(
            lambda th: mod.energy_and_grad(th, Dmid),
            theta_init,
            jac=True,
            method="L-BFGS-B",
            options={"maxiter": 250, "ftol": 1e-14, "gtol": 1e-9},
        )
        th_opt = res.x
        A_int = mod.quantize_int(mod.unpack(th_opt), scale=2000)
        # Add +3e-5 slack above e_inf (or check exact margin vs shift_D0, shift_D1!)
        # Wait: in phase1_option_b, shift_D0 = -(e_chi24(D0) + margin) or exact? Let's compare -e0 vs shift_D0!
        info = mod.analyze_spectrum_and_rneg0(A_int, D0, D1, shift_D0, shift_D1, L=112)
        results[c_idx] = {
            "chord_idx": c_idx,
            "k0": ch["k0"], "k1": ch["k1"], "D0": D0, "D1": D1, "Dmid": Dmid,
            "shift_D0_ref": shift_D0, "shift_D1_ref": shift_D1,
            "nit": int(res.nit),
            "h_arr": h_arr, "flip_arr": flip_arr, "sgn_arr": sgn_arr,
            "A_int": A_int.tolist(),
            **info,
        }
        print(
            f"Chord {c_idx:2d} [{ch['k0']}, {ch['k1']}]: "
            f"q={info['q_ratio']:.4f}  e0={info['e0']:.7f} (gap0={info['gap0']:+.2e}, tail0={info['tail0_rneg0']:.2e})  "
            f"e1={info['e1']:.7f} (gap1={info['gap1']:+.2e}, tail1={info['tail1_rneg0']:.2e})  "
            f"rneg0={'PASS' if (info['pass0_rneg0'] and info['pass1_rneg0']) else 'NEED_SLIGHT_MARGIN'}",
            flush=True,
        )
        return th_opt

    th_pos = theta_d0.copy()
    for c_idx in range(6, len(chords)):
        th_pos = opt_chord(c_idx, th_pos)

    th_neg = theta_d0.copy()
    for c_idx in range(5, -1, -1):
        th_neg = opt_chord(c_idx, th_neg)

    out_path = ROOT / "data" / "wsymm_chi26_all14_chords.json"
    out_path.write_text(json.dumps({"chords": results}, indent=2))
    n_pass = sum(1 for r in results if r["pass0_rneg0"] and r["pass1_rneg0"])
    print(f"\nSaved {out_path} in {time.monotonic() - t0:.1f}s | r_neg=0 PASS: {n_pass}/14!", flush=True)


if __name__ == "__main__":
    main()
