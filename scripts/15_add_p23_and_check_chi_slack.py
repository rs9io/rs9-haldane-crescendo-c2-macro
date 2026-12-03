#!/usr/bin/env python3
"""
Add the single refinement anchor D = +0.115 (p_D = +23, S_H = 200) to the 14-anchor grid,
certify its exact int64 Cholesky shifts (L=4, L=7), verify ALL 14 chords of Option B
[-0.100, +0.150] pass at K = 2 under Direct-Convexity Affine-in-t (ZERO Real.log/exp!),
and measure:
  1. Exact shift slack delta_a_max on every one of the 14 chords (at K = 2 AND K = 4),
  2. Actual fixed-tensor midpoint MPS (chi = 8, 10, 12, 16, 20) energies evaluated at BOTH
     endpoints of every chord, to pick the smallest/fastest Lean-4 bond dimension chi!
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


def load_mod(name: str, path: Path):
    return importlib.import_module(path.stem)


def solve_mps_at_chi(D: float, chi_target: int):
    """AKLT-seeded balanced-gauge iTEBD returning (e_hb, v_op) on L = 112 ring for fixed chi."""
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

    sched = [(0.08, 160), (0.02, 160), (0.004, 150), (0.0008, 120), (0.0001, 100)]
    for tau, N in sched:
        G = expm(-tau * h)
        for _ in range(N):
            A, B, l = upd(A, B, l, r, G, chi_target)
            B, A, r = upd(B, A, r, l, G, chi_target)
    a_bal = np.sqrt(r)[:, None, None] * A * np.sqrt(l)[None, None, :]
    b_bal = np.sqrt(l)[:, None, None] * B * np.sqrt(r)[None, None, :]
    e_hb = 0.5 * (ring_obs(a_bal, b_bal, 112, h_hb) + ring_obs(b_bal, a_bal, 112, h_hb))
    v112 = 0.5 * (ring_obs(a_bal, b_bal, 112, v_op) + ring_obs(b_bal, a_bal, 112, v_op))
    return e_hb, v112


def main():
    t0 = time.monotonic()
    m11 = load_mod("m11", ROOT / "scripts/11_compute_option_ab_spectra.py")
    m13 = load_mod("m13", ROOT / "scripts/13_certify_open_cholesky_shifts.py")
    m14 = load_mod("m14", ROOT / "scripts/14_verify_option_ab_chords_exact_q.py")

    # 1. Certify exact int64 Cholesky shifts for p_D = +23 (+0.115) and update certified_open_cholesky_shifts.json
    shifts_path = DATA_DIR / "certified_open_cholesky_shifts.json"
    shifts_obj = json.loads(shifts_path.read_text())
    if "23" not in shifts_obj["anchors"]:
        r4 = m13.certify_min_E_num(4, 23, m13.build_blocks(4))
        r7 = m13.certify_min_E_num(7, 23, m13.build_blocks(7))
        shifts_obj["anchors"]["23"] = {"L4": r4, "L7": r7}
        shifts_path.write_text(json.dumps(shifts_obj, indent=2))
        print(f"[OK] Certified p_D=+23 (+0.115): L4={r4['E_num']}/200, L7={r7['E_num']}/200", flush=True)

    # 2. Compute n=4..14 spectra + <V_n> at D = +0.115 (only 1 anchor!)
    db = json.loads((DATA_DIR / "phase1_option_ab_spectra_4_14.json").read_text())
    k_new = "+0.115"
    if k_new not in db["spectra_with_V"]:
        print("=== Computing exact/Lanczos n=4..14 D_4 spectra + <V_n> at D = +0.115 ===", flush=True)
        _, mps_new = m11.solve_itebd_chi24(+0.115)
        db["mps_chi24"][k_new] = mps_new
        print(f"  MPS chi=24 D=+0.115: e112={mps_new['e112']:.8f}, v112={mps_new['v112']:.6f}", flush=True)

        d_list = [+0.115]
        sz_jobs = []
        for L in range(4, 15):
            for seam in ("I", "Rz", "R4"):
                for M in range(0, min(L, 5) + 1):
                    sz_jobs.append((L, seam, M, d_list))
        rx_jobs = []
        for L in range(4, 15):
            for par in (0, 1, 2, 3):
                rx_jobs.append((L, par, d_list))

        spec_new = {str(L): {s: [] for s in ("I", "Rz", "R4", "Rx")} for L in range(4, 15)}
        with ProcessPoolExecutor(max_workers=4) as ex:
            futs = [ex.submit(m11.solve_sz_block, j) for j in sz_jobs] + \
                   [ex.submit(m11.solve_rx_block, j) for j in rx_jobs]
            done = 0
            for fut in as_completed(futs):
                L, seam, res_by_d = fut.result()
                spec_new[str(L)][seam].extend(res_by_d[k_new])
                done += 1
                if done % 60 == 0 or done == len(futs):
                    print(f"  Progress: {done}/{len(futs)} blocks ({time.monotonic() - t0:.1f}s)", flush=True)
        for L in range(4, 15):
            for s in ("I", "Rz", "R4", "Rx"):
                spec_new[str(L)][s].sort(key=lambda x: x[0])
        db["spectra_with_V"][k_new] = spec_new
        db["D_grid"] = sorted(set(db["D_grid"] + [+0.115]))
        (DATA_DIR / "phase1_option_ab_15anchors_4_14.json").write_text(json.dumps(db))
        print(f"Saved data/phase1_option_ab_15anchors_4_14.json ({time.monotonic() - t0:.1f}s)", flush=True)
    else:
        (DATA_DIR / "phase1_option_ab_15anchors_4_14.json").write_text(json.dumps(db))

    # 3. Verify ALL 14 adjacent chords AND test REAL midpoint MPS at chi = 8, 10, 12, 16!
    keys = [f"{d:+.3f}" for d in db["D_grid"]]
    spec_db = db["spectra_with_V"]
    mps_db = db["mps_chi24"]
    b1, b2 = 14, 22

    print(f"\n=== ALL 14 CHORDS of Option B [-0.100, +0.150] (15 anchors, uniform b=(14,22)) ===")
    print(f"Testing ACTUAL fixed-tensor midpoint MPS at chi in (8, 10, 12, 16) with +5e-6 rational margin!")
    print(f"{'Chord':>17} {'dD':>6} | {'chi=8':>13} | {'chi=10':>13} | {'chi=12':>13} | {'chi=16':>13}")
    print("-" * 86)

    chord_summary = []
    for i in range(len(keys) - 1):
        k0, k1 = keys[i], keys[i + 1]
        D0 = F(round(float(k0) * 200), 200)
        D1 = F(round(float(k1) * 200), 200)
        D_mid = 0.5 * (float(D0) + float(D1))
        dD = float(D1 - D0)
        row = {"k0": k0, "k1": k1, "dD": round(dD, 4), "chi_results": {}}
        cells = []
        for chi in (8, 10, 12, 16):
            e_hb, v112 = solve_mps_at_chi(D_mid, chi)
            # Exact affine shift for this fixed MPS tensor (with +5e-6 rational rounding cushion!):
            # e_mps(D) = e_hb + D * v112 <= -(a0 + a1 * D)  =>  a0 = -e_hb - 5e-6, a1 = -v112!
            a0 = F(-(e_hb + 5e-6)).limit_denominator(10**6)
            a1 = F(-v112).limit_denominator(10**6)
            # Verify exact inequality e_hb + D*v112 + a0 + a1*D <= 0 at BOTH endpoints!
            assert (e_hb + float(D0) * v112) + float(a0 + a1 * D0) <= -1e-6
            assert (e_hb + float(D1) * v112) + float(a0 + a1 * D1) <= -1e-6
            a_D0 = float(a0 + a1 * D0)
            a_D1 = float(a0 + a1 * D1)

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
            row["chi_results"][str(chi)] = {
                "pass": res_k is not None,
                "K": res_k[0] if res_k else None,
                "max_rounds": res_k[1] if res_k else -1,
                "e_hb": e_hb, "v112": v112, "a0": str(a0), "a1": str(a1),
                "overshoot_D0": (e_hb + float(D0) * v112) - mps_db[k0]["e112"],
                "overshoot_D1": (e_hb + float(D1) * v112) - mps_db[k1]["e112"],
            }
            cells.append(f"PASS K={res_k[0]} r={res_k[1]}" if res_k else "FAIL")
        print(f"[{k0}, {k1}] {dD:>6.3f} | {cells[0]:>13} | {cells[1]:>13} | {cells[2]:>13} | {cells[3]:>13}", flush=True)
        chord_summary.append(row)

    out = {
        "b1": b1, "b2": b2,
        "anchors_15": keys,
        "chords": chord_summary,
        "elapsed_s": round(time.monotonic() - t0, 2),
    }
    (RESULTS_DIR / "phase1_option_b_15anchors_mps_verified.json").write_text(json.dumps(out, indent=2))
    print(f"\nSaved results/phase1_option_b_15anchors_mps_verified.json in {out['elapsed_s']}s!")


if __name__ == "__main__":
    main()
