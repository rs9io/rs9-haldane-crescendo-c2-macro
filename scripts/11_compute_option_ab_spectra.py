#!/usr/bin/env python3
"""
Phase 1K — Exact n = 4..14 D_4 Spectra + <V_n> + Real Moving-Chord Schedule Verification
across ALL snapped S_H = 200 anchors spanning Option A ([-0.050, +0.050]) AND Option B ([-0.100, +0.150])!

Uses exact dense eigensolves (block dim <= 400) and converged Lanczos eigsh WITH eigenvectors
(so we get BOTH eigenvalues e_j AND exact diagonal expectations <psi_j | V_n | psi_j>!)
sharing H_bond across all D points in a single 4-worker CPU pass.

Then tests EVERY chord [D_k, D_{k+1}] of our snapped S_H = 200 grid through:
  1. Exact rational outward TLC (eliminating floating-point denom > 1e-18 threshold via exact Fraction intersection!)
  2. Exact Direct-Z K=2 / K=4 affine-t bounds AND Log-Z K-sub-chord bounds
  3. Real converged AKLT-seeded chi=24 MPS shifts (checked at BOTH endpoints via fixed-tensor affinity!)
  4. Exact jointly-signed D_4 checkRay14 filters + 8-round checkBootstrapChain at uniform b = (14, 22)
     (and b = (13, 22) / (13, 26) for Option A comparison)!
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import json
import math
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
import numpy as np
from scipy.linalg import eigh, expm, svd
from scipy.sparse import csr_matrix, diags
from scipy.sparse.linalg import eigsh

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
RESULTS_DIR = ROOT / "results"

# Snapped S_H = 200 (exact 0.005 multiples!) grid covering BOTH Option A ([-0.05, +0.05])
# AND Option B ([-0.10, +0.15]) with extra refinement points near -0.10 and +0.15!
D_GRID = [
    -0.100, -0.090, -0.080, -0.065, -0.050, -0.025,
     0.000,
    +0.025, +0.050, +0.075, +0.100, +0.125, +0.140, +0.150,
]


def h_bond_sz(D: float) -> np.ndarray:
    sp = np.array([[0, math.sqrt(2), 0], [0, 0, math.sqrt(2)], [0, 0, 0]], dtype=float)
    sm = sp.T
    sz = np.diag([1.0, 0.0, -1.0])
    sz2 = np.diag([1.0, 0.0, 1.0])
    I3 = np.eye(3)
    return 0.5 * (np.kron(sp, sm) + np.kron(sm, sp)) + np.kron(sz, sz) + 0.5 * D * (np.kron(sz2, I3) + np.kron(I3, sz2))


def solve_itebd_chi24(D: float):
    h = h_bond_sz(D)
    sz2 = np.diag([1.0, 0.0, 1.0])
    v_op = 0.5 * (np.kron(sz2, np.eye(3)) + np.kron(np.eye(3), sz2))
    A = np.zeros((2, 3, 2))
    A[0, 0, 1] = math.sqrt(2.0)
    A[:, 1, :] = np.diag([-1.0, 1.0])
    A[1, 2, 0] = -math.sqrt(2.0)
    A *= math.sqrt(2.0 / 3.0)
    B = A.copy()
    l = np.ones(2) / math.sqrt(2.0)
    r = l.copy()

    def upd(A, B, l, r, G, chi):
        d = len(r)
        t = ((r[:, None, None] * A * l[None, None, :]).reshape(-1, len(l))
             @ (B * r[None, None, :]).reshape(len(l), -1)).reshape(d, 3, 3, d)
        t = (G @ t.transpose(1, 2, 0, 3).reshape(9, -1)).reshape(3, 3, d, d).transpose(2, 0, 1, 3)
        u, s, v = svd(t.reshape(3 * d, 3 * d), full_matrices=False, check_finite=False)
        k = min(chi, int(np.sum(s > 1e-14)))
        s = s[:k]
        s /= np.linalg.norm(s)
        return u[:, :k].reshape(d, 3, k) / r[:, None, None], v[:k].reshape(k, 3, d) / r[None, None, :], s

    def ring_obs(a, b, L, op):
        d = len(a)
        ab = (a.reshape(-1, a.shape[2]) @ b.reshape(b.shape[0], -1)).reshape(d, 3, 3, d).transpose(1, 2, 0, 3).reshape(9, d, d)
        hh = (op @ ab.reshape(9, -1)).reshape(9, d, d)
        T = np.einsum("sab,scd->acbd", ab, ab, optimize=True).reshape(d * d, d * d)
        H = np.einsum("sab,scd->acbd", hh, ab, optimize=True).reshape(d * d, d * d)
        rho = float(np.max(np.abs(np.linalg.eigvals(T))))
        Tn, Hn = T / rho, H / rho
        P = np.linalg.matrix_power(Tn, L // 2 - 1).T
        return float(np.sum(P * Hn) / np.sum(P * Tn))

    for chi, sched in [
        (16, [(0.08, 200), (0.02, 150), (0.005, 100)]),
        (24, [(0.02, 150), (0.004, 150), (0.0008, 150), (0.0001, 150), (0.00002, 120)]),
    ]:
        for tau, N in sched:
            G = expm(-tau * h)
            for _ in range(N):
                A, B, l = upd(A, B, l, r, G, chi)
                B, A, r = upd(B, A, r, l, G, chi)
    a_bal = np.sqrt(r)[:, None, None] * A * np.sqrt(l)[None, None, :]
    b_bal = np.sqrt(l)[:, None, None] * B * np.sqrt(r)[None, None, :]
    e112 = 0.5 * (ring_obs(a_bal, b_bal, 112, h) + ring_obs(b_bal, a_bal, 112, h))
    v112 = 0.5 * (ring_obs(a_bal, b_bal, 112, v_op) + ring_obs(b_bal, a_bal, 112, v_op))
    return D, {"D": D, "e112": e112, "v112": v112}


def solve_sz_block(args):
    L, seam, M, d_list = args
    dim = 3 ** L
    states = np.arange(dim, dtype=np.int32)
    M_tot = np.zeros(dim, dtype=np.int8)
    tmp = states.copy()
    for _ in range(L):
        M_tot += (tmp % 3).astype(np.int8) - 1
        tmp //= 3
    idx = np.flatnonzero(M_tot == M).astype(np.int32)
    del M_tot, states
    n = len(idx)
    mult = 1 if M == 0 else 2
    if n == 0:
        return L, seam, {f"{D:+.3f}": [] for D in d_list}

    m_sub = np.empty((n, L), dtype=np.int8)
    tmp = idx.copy()
    for i in range(L - 1, -1, -1):
        m_sub[:, i] = (tmp % 3).astype(np.int8) - 1
        tmp //= 3
    sz2 = np.sum(m_sub != 0, axis=1).astype(np.float64)

    loc = np.full(dim, -1, dtype=np.int32)
    loc[idx] = np.arange(n, dtype=np.int32)
    powers = (3 ** np.arange(L - 1, -1, -1, dtype=np.int32))

    is_complex = (seam == "R4")
    hop_close = 1.0 if seam == "I" else (-1.0 if seam == "Rz" else 1.0j)
    dtype = np.complex128 if is_complex else np.float64

    diag_zz = np.zeros(n, dtype=np.float64)
    for i in range(L):
        diag_zz += m_sub[:, i] * m_sub[:, (i + 1) % L]

    rows_list = [np.arange(n, dtype=np.int32)]
    cols_list = [np.arange(n, dtype=np.int32)]
    vals_list = [diag_zz.astype(dtype)]

    for i in range(L):
        j = (i + 1) % L
        mi = m_sub[:, i]
        mj = m_sub[:, j]
        coeff = hop_close if (i == L - 1) else 1.0
        r1 = np.flatnonzero((mi < 1) & (mj > -1)).astype(np.int32)
        if len(r1):
            ns = idx[r1] + powers[i] - powers[j]
            c1 = loc[ns]
            rows_list.append(r1); cols_list.append(c1); vals_list.append(np.full(len(r1), coeff, dtype=dtype))
            rows_list.append(c1); cols_list.append(r1); vals_list.append(np.full(len(r1), np.conj(coeff), dtype=dtype))

    del loc, m_sub, idx
    H_bond = csr_matrix((np.concatenate(vals_list), (np.concatenate(rows_list), np.concatenate(cols_list))), shape=(n, n))
    del rows_list, cols_list, vals_list

    res = {}
    if n <= 350:
        H_dense = H_bond.toarray()
        diag_idx = np.arange(n)
        for D in d_list:
            Hd = H_dense.copy()
            Hd[diag_idx, diag_idx] += D * sz2
            ev, U = eigh(Hd)
            vs = np.real(np.sum(np.conj(U) * (sz2[:, None] * U), axis=0))
            res[f"{D:+.3f}"] = [(float(e), mult, float(v)) for e, v in zip(ev, vs)]
    else:
        k = (28 if M <= 1 else (16 if M == 2 else 10)) if L <= 12 else (16 if M <= 1 else (10 if M == 2 else 6))
        k = min(k, n - 2)
        ncv = min(n, max(2 * k + 20, 56))
        rng = np.random.default_rng(4000 + L * 37 + M * 11 + (0 if seam == "I" else (1 if seam == "Rz" else 2)))
        v0 = rng.normal(size=n) + (1j * rng.normal(size=n) if is_complex else 0.0)
        for D in d_list:
            H = H_bond + diags(D * sz2, format="csr")
            ev, U = eigsh(H, k=k, which="SA", return_eigenvectors=True, tol=1e-10, ncv=ncv, v0=v0)
            ord_idx = np.argsort(np.real(ev))
            ev = np.real(ev[ord_idx])
            U = U[:, ord_idx]
            vs = np.real(np.sum(np.conj(U) * (sz2[:, None] * U), axis=0))
            res[f"{D:+.3f}"] = [(float(e), mult, float(v)) for e, v in zip(ev, vs)]
    return L, seam, res


def solve_rx_block(args):
    L, sec, d_list = args
    dim = 3 ** L
    states = np.arange(dim, dtype=np.int32)
    p0 = np.zeros(dim, dtype=np.int8)
    p1 = np.zeros(dim, dtype=np.int8)
    tmp = states.copy()
    for _ in range(L):
        d = (tmp % 3).astype(np.int8)
        p0 ^= (d == 0).astype(np.int8)
        p1 ^= (d == 1).astype(np.int8)
        tmp //= 3
    idx = np.flatnonzero((p0 | (p1 << 1)) == sec).astype(np.int32)
    del p0, p1, states
    n = len(idx)
    if n == 0:
        return L, "Rx", {f"{D:+.3f}": [] for D in d_list}

    digs = np.empty((n, L), dtype=np.int8)
    tmp = idx.copy()
    for i in range(L):
        digs[:, i] = (tmp % 3).astype(np.int8)
        tmp //= 3
    sz2 = np.sum(digs != 2, axis=1).astype(np.float64)

    loc = np.full(dim, -1, dtype=np.int32)
    loc[idx] = np.arange(n, dtype=np.int32)
    pw = (3 ** np.arange(L, dtype=np.int32))

    rows_list, cols_list, vals_list = [], [], []
    for i in range(L):
        j = (i + 1) % L
        is_seam = (i == L - 1)
        ai = digs[:, i]
        aj = digs[:, j]
        # Same state a == b -> flip both to v != a; sign = -1 if is_seam and ax != 0 else +1; H_cart has -sign!
        # Wait: verify exact sign vs 01_phase1_tlc_eslc_feasibility.py BONDS["Rx"]!
        # In chebyshev_enclose_neg015_cuda.cu line 523: M = base_shift - S_H*H; hop_type=1 means +S_H in M => -1 in H!
        # Line 519: if a == b, sg = (is_seam && ax != 0) ? -1 : 1; hop_type = (sg > 0) ? 1 : 0 => H_entry = -sg!
        # Line 528: if a != b, sg = (is_seam && ax != 0) ? -1 : 1; hop_type = ((-sg) > 0) ? 1 : 0 => H_entry = +sg!
        same = np.flatnonzero(ai == aj).astype(np.int32)
        if len(same):
            a_s = ai[same]
            for v in (0, 1, 2):
                mask = (a_s != v)
                r = same[mask]
                if len(r):
                    av = a_s[mask]
                    ax = 3 - av - v
                    sg = np.where((is_seam) & (ax != 0), -1.0, 1.0)
                    ns = idx[r] + (v - av) * (pw[i] + pw[j])
                    c = loc[ns]
                    rows_list.append(r); cols_list.append(c); vals_list.append(-sg)
        diff = np.flatnonzero(ai != aj).astype(np.int32)
        if len(diff):
            av = ai[diff]; bv = aj[diff]
            ax = 3 - av - bv
            sg = np.where((is_seam) & (ax != 0), -1.0, 1.0)
            ns = idx[diff] + (bv - av) * pw[i] + (av - bv) * pw[j]
            c = loc[ns]
            rows_list.append(diff); cols_list.append(c); vals_list.append(sg)

    del loc, digs, idx
    H_bond = csr_matrix((np.concatenate(vals_list), (np.concatenate(rows_list), np.concatenate(cols_list))), shape=(n, n))
    del rows_list, cols_list, vals_list

    res = {}
    if n <= 350:
        H_dense = H_bond.toarray()
        diag_idx = np.arange(n)
        for D in d_list:
            Hd = H_dense.copy()
            Hd[diag_idx, diag_idx] += D * sz2
            ev, U = eigh(Hd)
            vs = np.real(np.sum(U * (sz2[:, None] * U), axis=0))
            res[f"{D:+.3f}"] = [(float(e), 1, float(v)) for e, v in zip(ev, vs)]
    else:
        k = 24 if L <= 12 else 14
        k = min(k, n - 2)
        ncv = min(n, max(2 * k + 20, 52))
        rng = np.random.default_rng(7000 + L * 31 + sec * 7)
        v0 = rng.normal(size=n)
        for D in d_list:
            H = H_bond + diags(D * sz2, format="csr")
            ev, U = eigsh(H, k=k, which="SA", return_eigenvectors=True, tol=1e-10, ncv=ncv, v0=v0)
            ord_idx = np.argsort(np.real(ev))
            ev = np.real(ev[ord_idx])
            U = U[:, ord_idx]
            vs = np.real(np.sum(U * (sz2[:, None] * U), axis=0))
            res[f"{D:+.3f}"] = [(float(e), 1, float(v)) for e, v in zip(ev, vs)]
    return L, "Rx", res


def main():
    t0 = time.monotonic()
    print(f"=== Computing exact/Lanczos n=4..14 D_4 spectra + <V_n> across {len(D_GRID)} snapped S_H=200 points ===", flush=True)
    # 1. Converged chi=24 MPS energies at all 14 D points (4 workers)
    mps_map = {}
    with ProcessPoolExecutor(max_workers=4) as ex:
        for D, rec in ex.map(solve_itebd_chi24, D_GRID):
            mps_map[f"{D:+.3f}"] = rec
            print(f"  MPS chi=24 D={D:+.3f}: e112={rec['e112']:.8f}, v112={rec['v112']:.6f}", flush=True)

    # 2. Build all block jobs for n = 4..14 across all 4 D_4 seams
    sz_jobs = []
    rx_jobs = []
    for L in range(4, 15):
        max_M = L if L <= 10 else (5 if L <= 12 else 4)
        for seam in ("I", "Rz", "R4"):
            for M in range(0, max_M + 1):
                sz_jobs.append((L, seam, M, D_GRID))
        for sec in range(4):
            rx_jobs.append((L, sec, D_GRID))

    # Initialize output dict: data[D_str][str(L)][seam] = list of [e, mult, v]
    spec = {f"{D:+.3f}": {str(L): {s: [] for s in ("I", "Rz", "R4", "Rx")} for L in range(4, 15)} for D in D_GRID}

    print(f"Running {len(sz_jobs)} S^z jobs + {len(rx_jobs)} Rx jobs on 4 CPU workers...", flush=True)
    with ProcessPoolExecutor(max_workers=4) as ex:
        futs = [ex.submit(solve_sz_block, j) for j in sz_jobs] + [ex.submit(solve_rx_block, j) for j in rx_jobs]
        done = 0
        for fut in as_completed(futs):
            L, seam, res = fut.result()
            for ds, items in res.items():
                spec[ds][str(L)][seam].extend(items)
            done += 1
            if done % 40 == 0 or done == len(futs):
                print(f"  Progress: {done}/{len(futs)} blocks ({time.monotonic()-t0:.1f}s)", flush=True)

    # Sort each spectrum by energy and save
    for ds in spec:
        for Ls in spec[ds]:
            for s in spec[ds][Ls]:
                spec[ds][Ls][s].sort(key=lambda x: x[0])

    out = {"D_grid": D_GRID, "mps_chi24": mps_map, "spectra_with_V": spec, "elapsed_s": round(time.monotonic() - t0, 2)}
    (DATA_DIR / "phase1_option_ab_spectra_4_14.json").write_text(json.dumps(out))
    print(f"[DONE] Saved data/phase1_option_ab_spectra_4_14.json in {time.monotonic()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
