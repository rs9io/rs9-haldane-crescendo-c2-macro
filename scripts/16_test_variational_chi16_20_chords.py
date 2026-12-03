#!/usr/bin/env python3
"""
Test converged AKLT-seeded chi = 16, 20, 24 MPS (proper tau=2e-5 schedule + exact L=112 evaluation)
on ALL 14 chords of the 15-anchor Option B [-0.100, +0.150] schedule at uniform b = (14, 22),
using Direct-Convexity Affine-in-t (K = 2, 4)!
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import importlib
import json
import math
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.linalg import expm, svd

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
DATA_DIR = ROOT / "data"
RESULTS_DIR = ROOT / "results"


def solve_mps_converged(args):
    D, chi_target = args
    sp = np.array([[0, math.sqrt(2), 0], [0, 0, math.sqrt(2)], [0, 0, 0]], dtype=float)
    sm = sp.T
    sz = np.diag([1.0, 0.0, -1.0])
    sz2 = np.diag([1.0, 0.0, 1.0])
    I3 = np.eye(3)
    h_hb = 0.5 * (np.kron(sp, sm) + np.kron(sm, sp)) + np.kron(sz, sz)
    v_op = 0.5 * (np.kron(sz2, I3) + np.kron(I3, sz2))
    h = h_hb + D * v_op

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

    # Full converged schedule down to tau = 2e-5!
    stages = [
        (min(16, chi_target), [(0.08, 200), (0.02, 180), (0.005, 150)]),
        (chi_target, [(0.02, 150), (0.004, 150), (0.0008, 150), (0.0001, 150), (0.00002, 150)]),
    ]
    for chi, sched in stages:
        for tau, N in sched:
            G = expm(-tau * h)
            for _ in range(N):
                A, B, l = upd(A, B, l, r, G, chi)
                B, A, r = upd(B, A, r, l, G, chi)
    a_bal = np.sqrt(r)[:, None, None] * A * np.sqrt(l)[None, None, :]
    b_bal = np.sqrt(l)[:, None, None] * B * np.sqrt(r)[None, None, :]
    e_hb = 0.5 * (ring_obs(a_bal, b_bal, 112, h_hb) + ring_obs(b_bal, a_bal, 112, h_hb))
    v112 = 0.5 * (ring_obs(a_bal, b_bal, 112, v_op) + ring_obs(b_bal, a_bal, 112, v_op))
    return D, chi_target, e_hb, v112


def main():
    t0 = time.monotonic()
    m14 = importlib.import_module("14_verify_option_ab_chords_exact_q")
    db = json.loads((DATA_DIR / "phase1_option_ab_15anchors_4_14.json").read_text())
    keys = [f"{d:+.3f}" for d in db["D_grid"]]
    spec_db = db["spectra_with_V"]
    mps_db = db["mps_chi24"]
    b1, b2 = 14, 22

    # Compute converged midpoint MPS at chi = 16, 20, 24 in parallel on 4 CPU workers!
    chords = [(keys[i], keys[i + 1]) for i in range(len(keys) - 1)]
    jobs = []
    for k0, k1 in chords:
        D_mid = 0.5 * (float(k0) + float(k1))
        for chi in (16, 20, 24):
            jobs.append((D_mid, chi))

    mps_mid = {}
    with ProcessPoolExecutor(max_workers=4) as ex:
        for D_mid, chi, e_hb, v112 in ex.map(solve_mps_converged, jobs):
            mps_mid[(round(D_mid, 6), chi)] = (e_hb, v112)
    print(f"Computed {len(jobs)} converged midpoint MPS tensors in {time.monotonic() - t0:.1f}s!\n")

    print(f"{'Chord':>17} {'dD':>6} | {'chi=16 (ov)':>23} | {'chi=20 (ov)':>23} | {'chi=24 (ov)':>23}")
    print("-" * 104)
    out_rows = []
    for k0, k1 in chords:
        D0 = F(round(float(k0) * 200), 200)
        D1 = F(round(float(k1) * 200), 200)
        D_mid = round(0.5 * (float(D0) + float(D1)), 6)
        dD = float(D1 - D0)
        cells = []
        row = {"k0": k0, "k1": k1, "dD": round(dD, 4), "chi": {}}
        for chi in (16, 20, 24):
            e_hb, v112 = mps_mid[(D_mid, chi)]
            a0 = F(-(e_hb + 5e-6)).limit_denominator(10**6)
            a1 = F(-v112).limit_denominator(10**6)
            a_D0 = float(a0 + a1 * D0)
            a_D1 = float(a0 + a1 * D1)
            ov = max((e_hb + float(D0) * v112) - mps_db[k0]["e112"],
                     (e_hb + float(D1) * v112) - mps_db[k1]["e112"])
            Z0_1, WV0_1 = m14.eval_Z_WV_from_spec(spec_db[k0], b1, a_D0)
            Z1_1, WV1_1 = m14.eval_Z_WV_from_spec(spec_db[k1], b1, a_D1)
            Z0_2, WV0_2 = m14.eval_Z_WV_from_spec(spec_db[k0], b2, a_D0)
            Z1_2, WV1_2 = m14.eval_Z_WV_from_spec(spec_db[k1], b2, a_D1)
            res_k = None
            for K in (2, 4):
                ok = True
                max_rds = 0
                for j in range(K):
                    t_lo, t_hi = F(j, K), F(j + 1, K)
                    b1_0, b1_1 = m14.affine_direct_Z_bounds(Z0_1, WV0_1, Z1_1, WV1_1, D0, D1, b1, a1, t_lo, t_hi)
                    b2_0, b2_1 = m14.affine_direct_Z_bounds(Z0_2, WV0_2, Z1_2, WV1_2, D0, D1, b2, a1, t_lo, t_hi)
                    rds, p0, q0 = m14.eval_subinterval_bootstrap(b1, b2, b1_0, b1_1, b2_0, b2_1)
                    if rds < 0:
                        ok = False
                        break
                    max_rds = max(max_rds, rds)
                if ok:
                    res_k = (K, max_rds)
                    break
            row["chi"][str(chi)] = {
                "pass": res_k is not None,
                "K": res_k[0] if res_k else None,
                "max_rounds": res_k[1] if res_k else -1,
                "max_ov": ov, "e_hb": e_hb, "v112": v112, "a0": str(a0), "a1": str(a1),
            }
            tag = f"PASS K={res_k[0]} r={res_k[1]}" if res_k else "FAIL       "
            cells.append(f"{tag} ({ov:.1e})")
        print(f"[{k0}, {k1}] {dD:>6.3f} | {cells[0]:>23} | {cells[1]:>23} | {cells[2]:>23}", flush=True)
        out_rows.append(row)

    (RESULTS_DIR / "phase1_option_b_15anchors_chi16_24.json").write_text(
        json.dumps({"b1": b1, "b2": b2, "anchors_15": keys, "chords": out_rows, "elapsed_s": round(time.monotonic() - t0, 2)}, indent=2)
    )
    print(f"\nDONE in {time.monotonic() - t0:.1f}s!")


if __name__ == "__main__":
    main()
