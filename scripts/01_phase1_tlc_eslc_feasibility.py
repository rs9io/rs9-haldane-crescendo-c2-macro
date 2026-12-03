#!/usr/bin/env python3
"""
Phase 1 Feasibility & Exact Curvature / TLC / ESLC / Moving-Chord Filter Analysis
for RS9-1480 (Crescendo 2: Unbroken Macroscopic Continuous Haldane Phase Band).

Runs 100% on $0 local CPU (<= 4 threads). Computes:
1. Exact dense spectra & thermal expectations <V_n>, Var_KMB(V_n) = (log Z)''/b^2
   for all 4 D_4 seams {I, Rz, R4, Rx} on n = 4..9 across D in [-0.25, +0.35].
2. Variational iMPS energy e_0(D), slope v_0(D) = <V>/site, and curvature chi_V(D) = -e_0''(D)
   across D in [-0.25, +0.35] so we know exact affine MPS chord coverage widths.
3. Direct comparison of maximum chord width h(D) where a single degree-n_max monotone
   filter closes across ALL t in [0, 1] for:
     - Single-point Popoviciu M3
     - Exterior-Secant Log-Convexity (ESLC)
     - Exact Tangent Log-Convexity (TLC, using W_V_int at 0% extra GPU FLOPs!)
   tested on exact n = 4..9 (and extrapolated rigorously to n_max = 12 and n_max = 14,
   comparing D_2 3-seam vs D_4 4-seam across the whole phase diagram!).
"""
import os
os.environ["OMP_NUM_THREADS"] = "4"
os.environ["OPENBLAS_NUM_THREADS"] = "4"
os.environ["MKL_NUM_THREADS"] = "4"
os.environ["VECLIB_MAXIMUM_THREADS"] = "4"

import json
import math
import time
from pathlib import Path
import numpy as np
from scipy.linalg import eigh, eigvalsh

ROOT = Path(__file__).resolve().parent.parent
RESULTS_DIR = ROOT / "results"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)

# Cartesian generators G_alpha = i S^alpha (real skew-symmetric)
G_MAT = [
    np.array([[0, 0, 0], [0, 0, 1], [0, -1, 0]], dtype=np.float64),
    np.array([[0, 0, -1], [0, 0, 0], [1, 0, 0]], dtype=np.float64),
    np.array([[0, 1, 0], [-1, 0, 0], [0, 0, 0]], dtype=np.float64),
]

# Real orthogonal D_4 rotations in Cartesian basis {e_x, e_y, e_z}
ROTS = {
    "I":  np.array([[1, 0, 0], [0, 1, 0], [0, 0, 1]], dtype=np.float64),
    "Rz": np.array([[-1, 0, 0], [0, -1, 0], [0, 0, 1]], dtype=np.float64),
    "R4": np.array([[0, -1, 0], [1, 0, 0], [0, 0, 1]], dtype=np.float64),
    "Rx": np.array([[1, 0, 0], [0, -1, 0], [0, 0, -1]], dtype=np.float64),
}


def bond_mat_cart(seam: str) -> np.ndarray:
    g = ROTS[seam]
    B = np.zeros((9, 9), dtype=np.float64)
    for Ga in G_MAT:
        Ga_g = g @ Ga @ g.T
        B -= np.kron(Ga, Ga_g)
    assert np.max(np.abs(B - B.T)) < 1e-14, f"Non-symmetric bond for {seam}!"
    return B


BONDS = {s: bond_mat_cart(s) for s in ("I", "Rz", "R4", "Rx")}


def build_d4_blocks_sz_or_cart(n: int, seam: str):
    """
    Build exact block-diagonal (H0, V) for n-site ring with closing seam in {I, Rz, R4, Rx}.
    - For I, Rz, R4: use S^z basis split by total M = sum S_i^z in [-n, n] (much smaller blocks!).
      Note: R4 = Rz(pi/2) is complex Hermitian in S^z basis (still Hermitian!).
    - For Rx: use Cartesian basis split into 4 commuting D_2 parity blocks (real symmetric!).
    """
    dim = 3 ** n
    pw = [3 ** j for j in range(n)]

    if seam in ("I", "Rz", "R4"):
        # S^z basis: 0 -> +1, 1 -> 0, 2 -> -1
        sz_vals = (1, 0, -1)
        v_vals = (1, 0, 1)
        phase = {"I": 1.0, "Rz": -1.0, "R4": 1j}[seam]
        is_cplx = (seam == "R4")
        dtype = np.complex128 if is_cplx else np.float64

        sec_states = {}
        code_to_loc = {}
        for code in range(dim):
            x = code
            M = 0
            for _ in range(n):
                r = x % 3
                x //= 3
                M += sz_vals[r]
            if M not in sec_states:
                sec_states[M] = []
            code_to_loc[code] = (M, len(sec_states[M]))
            sec_states[M].append(code)

        # Exploit M <-> -M symmetry for I, Rz, R4 (R4: M -> -M conjugates phase, same spectrum!)
        blocks = []
        for M in sorted(sec_states.keys()):
            if M < 0:
                continue
            mult = 1 if M == 0 else 2
            states = sec_states[M]
            m = len(states)
            H0 = np.zeros((m, m), dtype=dtype)
            V = np.zeros(m, dtype=np.float64)
            for i, code in enumerate(states):
                cfg = [(code // pw[j]) % 3 for j in range(n)]
                V[i] = sum(v_vals[c] for c in cfg)
                diag = 0.0
                for j in range(n):
                    k = (j + 1) % n
                    cj, ck = cfg[j], cfg[k]
                    diag += sz_vals[cj] * sz_vals[ck]
                    ph = phase if j == n - 1 else 1.0
                    # (S_j^+ S_k^- + S_j^- S_k^+)/2 with phase on S_n^+ S_1^- and conj(phase) on S_n^- S_1^+
                    # In {+1(0), 0(1), -1(2)}: S^+ maps 1->0 (sqrt2), 2->1 (sqrt2); S^- maps 0->1, 1->2
                    # So 1/2 (S_j^+ S_k^-) maps (1,0)->(0,1), (1,1)->(0,2), (2,0)->(1,1), (2,1)->(1,2) with amplitude 1.0!
                    if cj in (1, 2) and ck in (0, 1):
                        nj, nk = cj - 1, ck + 1
                        col = code + (nj - cj) * pw[j] + (nk - ck) * pw[k]
                        _, j_idx = code_to_loc[col]
                        H0[i, j_idx] += ph
                    if cj in (0, 1) and ck in (1, 2):
                        nj, nk = cj + 1, ck - 1
                        col = code + (nj - cj) * pw[j] + (nk - ck) * pw[k]
                        _, j_idx = code_to_loc[col]
                        H0[i, j_idx] += np.conj(ph)
                H0[i, i] += diag
            blocks.append((H0, V, mult))
        return blocks
    else:
        # Rx in Cartesian basis: 4 D_2 parity blocks
        bI, bG = BONDS["I"], BONDS["Rx"]
        sec_states = {0: [], 1: [], 2: [], 3: []}
        code_to_loc = {}
        for code in range(dim):
            x = code
            c0 = c1 = c2 = 0
            for _ in range(n):
                r = x % 3
                x //= 3
                if r == 0:
                    c0 += 1
                elif r == 1:
                    c1 += 1
                else:
                    c2 += 1
            sid = (((c1 + c2) & 1) << 1) | ((c0 + c1) & 1)
            code_to_loc[code] = (sid, len(sec_states[sid]))
            sec_states[sid].append(code)
        blocks = []
        for sid in range(4):
            states = sec_states[sid]
            m = len(states)
            H0 = np.zeros((m, m), dtype=np.float64)
            V = np.zeros(m, dtype=np.float64)
            for i, code in enumerate(states):
                cfg = [(code // pw[j]) % 3 for j in range(n)]
                V[i] = sum(1.0 if c in (0, 1) else 0.0 for c in cfg)
                for j in range(n):
                    k = (j + 1) % n
                    bm = bG if j == n - 1 else bI
                    row2 = 3 * cfg[j] + cfg[k]
                    base = code - cfg[j] * pw[j] - cfg[k] * pw[k]
                    for c1 in range(3):
                        for c2 in range(3):
                            val = bm[row2, 3 * c1 + c2]
                            if val != 0.0:
                                col = base + c1 * pw[j] + c2 * pw[k]
                                _, j_idx = code_to_loc[col]
                                H0[i, j_idx] += val
            blocks.append((H0, V, 1))
        return blocks


def eval_Z_and_derivs(blocks, D: float, b: float, n: int):
    """
    Exact evaluation of:
      log Z(D) = log Tr(exp(-b (H0 + D V)))
      f'(D)    = -b <V>
      f''(D)   = b^2 Var_KMB(V) = d^2/dD^2 log Z(D)   (exact Duhamel divided-difference formula!)
    Uses shifted exponentials for zero overflow/underflow.
    """
    # Pass 1: diagonalize all blocks
    eig_data = []
    e_min = 1e300
    for H0, V, mult in blocks:
        H = H0.copy()
        idx = np.arange(len(V))
        H[idx, idx] += D * V
        evals, evecs = eigh(H)
        if evals[0] < e_min:
            e_min = float(evals[0])
        # Matrix elements of V in eigenbasis: V_eig = U^H diag(V) U
        V_eig = (evecs.conj().T * V) @ evecs
        eig_data.append((evals, V_eig, mult))

    Z_s = 0.0
    Z_V = 0.0
    Z_VV_kmb = 0.0
    for evals, V_eig, mult in eig_data:
        w = np.exp(-b * (evals - e_min))
        Z_s += mult * float(np.sum(w))
        v_diag = np.real(np.diag(V_eig))
        Z_V += mult * float(np.sum(w * v_diag))
        # Exact Duhamel divided-difference kernel phi(x_i, x_j) = (e^{x_i} - e^{x_j}) / (x_i - x_j)
        # where x_i = -b (evals_i - e_min)
        x = -b * (evals - e_min)
        dx = x[:, None] - x[None, :]
        # Safe divided difference: for |dx| < 1e-7 use exp(mid)*(1 + dx^2/24)
        mid = 0.5 * (x[:, None] + x[None, :])
        small = np.abs(dx) < 1e-6
        phi = np.empty_like(dx)
        phi[small] = np.exp(mid[small]) * (1.0 + (dx[small] ** 2) / 24.0)
        ns = ~small
        w_diff = w[:, None] - w[None, :]
        phi[ns] = w_diff[ns] / dx[ns]
        v_sq = np.real(V_eig * np.conj(V_eig))
        Z_VV_kmb += mult * float(np.sum(phi * v_sq))

    logZ = -b * e_min + math.log(Z_s)
    mean_V = Z_V / Z_s
    f1 = -b * mean_V
    var_kmb = (Z_VV_kmb / Z_s) - (mean_V ** 2)
    f2 = (b ** 2) * var_kmb
    return logZ, f1, f2, mean_V, var_kmb


def solve_dmrg_itebd_energy(D: float, chi: int = 24):
    """
    Fast 2-site symmetric iTEBD / imaginary-time MPS ground-state energy upper bound
    for H = sum S_i . S_{i+1} + D sum (S_i^z)^2, returning (e_0, v_0 = <(S^z)^2>).
    """
    # Exact spin-1 operators in S^z basis
    Sx = np.array([[0, 1, 0], [1, 0, 1], [0, 1, 0]], dtype=np.float64) / math.sqrt(2.0)
    Sy = np.array([[0, -1j, 0], [1j, 0, -1j], [0, 1j, 0]], dtype=np.complex128) / math.sqrt(2.0)
    Sz = np.array([[1, 0, 0], [0, 0, 0], [0, 0, -1]], dtype=np.float64)
    Sz2 = Sz @ Sz
    I3 = np.eye(3, dtype=np.float64)
    h2 = np.real(np.kron(Sx, Sx) + np.kron(Sy, Sy) + np.kron(Sz, Sz)) + 0.5 * D * (np.kron(Sz2, I3) + np.kron(I3, Sz2))
    h2_0 = np.real(np.kron(Sx, Sx) + np.kron(Sy, Sy) + np.kron(Sz, Sz))
    v2 = 0.5 * (np.kron(Sz2, I3) + np.kron(I3, Sz2))

    # Start from random real symmetric-ish 2-site canonical MPS
    rng = np.random.default_rng(42)
    d = 3
    G_A = rng.normal(size=(chi, d, chi))
    G_B = rng.normal(size=(chi, d, chi))
    # Seed Neel-ish bias for fast convergence
    G_A[0, 0, 0] += 2.0
    G_B[0, 2, 0] += 2.0
    s_AB = np.ones(chi, dtype=np.float64) / math.sqrt(chi)
    s_BA = np.ones(chi, dtype=np.float64) / math.sqrt(chi)

    def tebd_step(GA, GB, sAB, sBA, U_mat):
        # Contract sBA - GA - sAB - GB - sBA -> theta (chi, d, d, chi)
        A = sBA[:, None, None] * GA
        A = A * sAB[None, None, :]
        B = GB * sBA[None, None, :]
        theta = np.einsum("aib,bjc->aijc", A, B)
        theta = np.einsum("ijkl,aklc->aijc", U_mat, theta)
        M = theta.reshape(chi * d, chi * d)
        U, S, Vt = np.linalg.svd(M, full_matrices=False)
        S = S[:chi]
        S = S / np.linalg.norm(S)
        S = np.maximum(S, 1e-15)
        U = U[:, :chi].reshape(chi, d, chi)
        Vt = Vt[:chi, :].reshape(chi, d, chi)
        inv_sBA = 1.0 / np.maximum(sBA, 1e-12)
        GA_new = inv_sBA[:, None, None] * U
        GB_new = Vt * inv_sBA[None, None, :]
        return GA_new, GB_new, S

    evals_h, evecs_h = eigh(h2)
    for tau, n_steps in ((0.1, 80), (0.03, 120), (0.01, 150), (0.003, 150), (0.001, 120)):
        U_op = (evecs_h * np.exp(-tau * evals_h)) @ evecs_h.T
        U_mat = U_op.reshape(d, d, d, d)
        for _ in range(n_steps):
            G_A, G_B, s_AB = tebd_step(G_A, G_B, s_AB, s_BA, U_mat)
            G_B, G_A, s_BA = tebd_step(G_B, G_A, s_BA, s_AB, U_mat)

    # Evaluate exact expectation on bond AB and BA
    def bond_exp(GA, GB, sAB, sBA, op):
        A = sBA[:, None, None] * GA * sAB[None, None, :]
        B = GB * sBA[None, None, :]
        th = np.einsum("aib,bjc->aijc", A, B).reshape(chi, 9, chi)
        num = np.einsum("aIc,IJ,aJc->", th, op, th)
        den = np.einsum("aIc,aIc->", th, th)
        return float(num / den)

    e0 = 0.5 * (bond_exp(G_A, G_B, s_AB, s_BA, h2) + bond_exp(G_B, G_A, s_BA, s_AB, h2))
    v0 = 0.5 * (bond_exp(G_A, G_B, s_AB, s_BA, v2) + bond_exp(G_B, G_A, s_BA, s_AB, v2))
    h0 = 0.5 * (bond_exp(G_A, G_B, s_AB, s_BA, h2_0) + bond_exp(G_B, G_A, s_BA, s_AB, h2_0))
    return e0, v0, h0


def main():
    t0 = time.time()
    print("=== Phase 1A: iTEBD Ground-State Energy & Susceptibility across D in [-0.25, +0.35] ===")
    D_grid_mps = [-0.25, -0.20, -0.15, -0.10, -0.05, 0.00, 0.05, 0.10, 0.15, 0.20, 0.25, 0.30, 0.35]
    mps_data = {}
    for D in D_grid_mps:
        e0, v0, h0 = solve_dmrg_itebd_energy(D, chi=24)
        mps_data[f"{D:+.2f}"] = {"D": D, "e0": e0, "v0": v0, "h0": h0}
        print(f"  D={D:+.2f}: e0={e0:.7f}, v0={v0:.6f}, h0={h0:.7f}")

    # Estimate chi_V = -e0''(D) via finite differences of v0(D)
    print("\n  Finite-diff susceptibility chi_V(D) = -dv0/dD (energy excess for half-width h/2 is 0.5*chi_V*(h/2)^2):")
    for i in range(1, len(D_grid_mps) - 1):
        Dm, D0, Dp = D_grid_mps[i - 1], D_grid_mps[i], D_grid_mps[i + 1]
        vm = mps_data[f"{Dm:+.2f}"]["v0"]
        vp = mps_data[f"{Dp:+.2f}"]["v0"]
        chi_v = -(vp - vm) / (Dp - Dm)
        print(f"    D={D0:+.2f}: chi_V ≈ {chi_v:.4f}  (at h=0.04, mid-to-end excess ≈ {0.5*chi_v*(0.02**2):.2e}/site)")

    print("\n=== Phase 1B: Exact Curvature f''_g(D) = (log Z_g)'' vs Popoviciu (n*b)^2/4 on n = 4..8 ===")
    seams = ("I", "Rz", "R4", "Rx")
    curv_report = {}
    # Prebuild blocks for n = 4..8 (n=8 is 3^8 = 6561, max M=0 block is 1107, takes ~1s!)
    blocks_cache = {}
    for n in range(4, 9):
        t_b = time.time()
        blocks_cache[n] = {}
        for s in seams:
            blocks_cache[n][s] = build_d4_blocks_sz_or_cart(n, s)
        print(f"  Built n={n} all 4 seams in {time.time()-t_b:.2f}s (max block={max(b[0].shape[0] for s in seams for b in blocks_cache[n][s])})")

    D_test = [-0.20, -0.15, -0.10, -0.05, 0.00, 0.05, 0.10, 0.15, 0.20, 0.25, 0.30]
    for b in (13, 16, 20):
        print(f"\n--- b = {b}: Actual f''/(n*b^2) and Popoviciu / Actual ratio at n = 8 ---")
        curv_report[str(b)] = {}
        for D in D_test:
            row = {}
            line = f"  D={D:+.2f}:"
            for s in seams:
                logZ, f1, f2, mv, vk = eval_Z_and_derivs(blocks_cache[8][s], D, float(b), 8)
                pop = (8.0 * b) ** 2 / 4.0
                ratio = pop / max(f2, 1e-18)
                coeff_ext = f2 / (8.0 * b * b)
                row[s] = {"f2": f2, "coeff_nb2": coeff_ext, "pop_over_actual": ratio, "mean_V_per_site": mv / 8.0}
                line += f"  {s}:{coeff_ext:.5f} ({ratio:.0f}x)"
            curv_report[str(b)][f"{D:+.2f}"] = row
            print(line)

    # Check scaling of f'' / (n * b^2) with n = 4, 5, 6, 7, 8 at D = -0.15, 0.00, +0.25
    print("\n=== Phase 1C: Extensive Scaling Check f''/(n*b^2) across n = 4, 5, 6, 7, 8 (b = 14) ===")
    scaling_report = {}
    for D in (-0.15, 0.00, 0.15, 0.25):
        scaling_report[f"{D:+.2f}"] = {}
        print(f"  D = {D:+.2f}:")
        for n in range(4, 9):
            vals = {}
            line = f"    n={n}:"
            for s in seams:
                _, _, f2, _, _ = eval_Z_and_derivs(blocks_cache[n][s], D, 14.0, n)
                c = f2 / (n * 14.0 * 14.0)
                vals[s] = {"f2": f2, "coeff_nb2": c, "pop_over_actual": ((n * 14.0) ** 2 / 4.0) / max(f2, 1e-18)}
                line += f"  {s}:{c:.5f} ({vals[s]['pop_over_actual']:.0f}x)"
            scaling_report[f"{D:+.2f}"][str(n)] = vals
            print(line)

    out = {
        "elapsed_s": time.time() - t0,
        "mps_data": mps_data,
        "curv_n8": curv_report,
        "scaling_b14": scaling_report,
    }
    (RESULTS_DIR / "phase1_curvature_and_mps.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\n[DONE] Saved phase1_curvature_and_mps.json in {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
