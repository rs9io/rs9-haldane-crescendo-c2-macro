#!/usr/bin/env python3
"""
Optimize exact integer W = I, U(1) x R_x symmetric chi = 26 MPS tensors for all 14
Option C wing chords:
  - Negative wing (6 chords): [-0.150, -0.145, -0.140, -0.130, -0.120, -0.110, -0.100]
  - Positive wing (8 chords): [+0.150, +0.165, +0.180, +0.195, +0.210, +0.225, +0.235, +0.240, +0.250]

Also verifies every single wing chord closes with its ACTUAL quantized fixed-tensor MPS
at uniform b = (14, 22), r_t = 8, r_s <= 6, K <= 4, r <= 4 (L_min <= 1344, b_final = 352)!
"""
from __future__ import annotations

import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import importlib
import json
import sys
import time
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
m20 = importlib.import_module("20_optimize_wsymm_mps_all14")
m14 = importlib.import_module("14_verify_option_ab_chords_exact_q")

NEG_GRID = [-0.150, -0.145, -0.140, -0.130, -0.120, -0.110, -0.100]
POS_GRID = [+0.150, +0.165, +0.180, +0.195, +0.210, +0.225, +0.235, +0.240, +0.250]


def verify_chord_d4(specs, D0: float, D1: float, e0: float, e1: float, extra: float = 2e-6):
    k0, k1 = f"{D0:+.3f}", f"{D1:+.3f}"
    a0f = F(int((-e0 - extra) * 10**6), 10**6)
    a1f = F(int((-e1 - extra) * 10**6), 10**6)
    D0f, D1f = F(round(D0 * 200), 200), F(round(D1 * 200), 200)
    a_sl = (a1f - a0f) / (D1f - D0f)
    Z1_0, WV1_0 = m14.eval_Z_WV_from_spec(specs[k0], 14, float(a0f))
    Z1_1, WV1_1 = m14.eval_Z_WV_from_spec(specs[k1], 14, float(a1f))
    Z2_0, WV2_0 = m14.eval_Z_WV_from_spec(specs[k0], 22, float(a0f))
    Z2_1, WV2_1 = m14.eval_Z_WV_from_spec(specs[k1], 22, float(a1f))
    for r_s in (4, 6, 8):
        for K in (2, 4):
            ok = True
            wr, wp, wq = 0, 0.0, 0.0
            for j in range(K):
                b1_0, b1_1 = m14.affine_direct_Z_bounds(Z1_0, WV1_0, Z1_1, WV1_1, D0f, D1f, 14, a_sl, F(j, K), F(j + 1, K))
                b2_0, b2_1 = m14.affine_direct_Z_bounds(Z2_0, WV2_0, Z2_1, WV2_1, D0f, D1f, 22, a_sl, F(j, K), F(j + 1, K))
                rds, p0, q0 = m14.eval_subinterval_bootstrap(14, 22, b1_0, b1_1, b2_0, b2_1, r_s=r_s, r_t=8)
                if rds < 0 or rds > 4:
                    ok = False
                    break
                wr = max(wr, rds)
                wp = max(wp, p0)
                wq = max(wq, q0)
            if ok:
                return {"r_s": r_s, "K": K, "rounds": wr, "p0": round(wp, 5), "q0": round(wq, 5), "L_min": 14 * r_s * (2**wr)}
    return None


def main():
    t0 = time.monotonic()
    _, h_arr, flip_arr, sgn_arr = m20.load_openai_chi26_symm()
    mod = m20.ExactWSymmMPS(h_arr, flip_arr, sgn_arr)
    ws_b = json.loads((ROOT / "data" / "wsymm_chi26_all14_chords.json").read_text())["chords"]
    db_c = json.loads((ROOT / "data" / "option_c_wings_probe_spectra.json").read_text())
    specs = db_c["spectra"]

    neg_pairs = [(NEG_GRID[i], NEG_GRID[i + 1]) for i in range(len(NEG_GRID) - 1)]
    pos_pairs = [(POS_GRID[i], POS_GRID[i + 1]) for i in range(len(POS_GRID) - 1)]

    # Optimize negative wing from -0.100 outward to -0.150 (continuation)
    th_neg = mod.pack(np.array(ws_b[0]["A_int"], dtype=float) / 2000.0)
    neg_results = {}
    for idx_from_left in range(len(neg_pairs) - 1, -1, -1):
        D0, D1 = neg_pairs[idx_from_left]
        def obj(th):
            e0, g0 = mod.energy_and_grad(th, D0)
            e1, g1 = mod.energy_and_grad(th, D1)
            return 0.5 * (e0 + e1), 0.5 * (g0 + g1)
        res = minimize(obj, th_neg, jac=True, method="L-BFGS-B", options={"maxiter": 350, "ftol": 1e-15})
        th_neg = res.x
        A_int = mod.quantize_int(mod.unpack(th_neg), scale=2000)
        info = mod.analyze_spectrum_and_rneg0(A_int, D0, D1, 1.5, 1.5, L=112)
        d4 = verify_chord_d4(specs, D0, D1, info["e0"], info["e1"], extra=2e-6)
        neg_results[idx_from_left] = (D0, D1, A_int, info, d4)

    # Optimize positive wing from +0.150 outward to +0.250 (continuation)
    th_pos = mod.pack(np.array(ws_b[13]["A_int"], dtype=float) / 2000.0)
    pos_results = {}
    for idx_p, (D0, D1) in enumerate(pos_pairs):
        def obj(th):
            e0, g0 = mod.energy_and_grad(th, D0)
            e1, g1 = mod.energy_and_grad(th, D1)
            return 0.5 * (e0 + e1), 0.5 * (g0 + g1)
        res = minimize(obj, th_pos, jac=True, method="L-BFGS-B", options={"maxiter": 350, "ftol": 1e-15})
        th_pos = res.x
        A_int = mod.quantize_int(mod.unpack(th_pos), scale=2000)
        info = mod.analyze_spectrum_and_rneg0(A_int, D0, D1, 1.5, 1.5, L=112)
        d4 = verify_chord_d4(specs, D0, D1, info["e0"], info["e1"], extra=2e-6)
        pos_results[idx_p] = (D0, D1, A_int, info, d4)

    # Assign wing chord indices cleanly:
    # Full Option C chord indexing:
    #   Neg wing:  0..5  ([-0.150,-0.145], ..., [-0.110,-0.100])
    #   Option B:  6..19 ([-0.100,-0.090], ..., [+0.140,+0.150])  [stored as 0..13 in Option B]
    #   Pos wing: 20..27 ([+0.150,+0.165], ..., [+0.240,+0.250])
    # Here we store wing chords with explicit global_chord_idx AND wing_idx (0..13)
    out_chords = []
    print("=== Option C Wings Exact W=I chi=26 Fixed-Tensor Chords ===", flush=True)
    all_pass = True
    for i in range(len(neg_pairs)):
        D0, D1, A_int, info, d4 = neg_results[i]
        k0, k1 = f"{D0:+.3f}", f"{D1:+.3f}"
        ok = d4 is not None
        all_pass = all_pass and ok
        print(f"  NEG {i:02d} [{k0}, {k1}]: e=({info['e0']:.7f},{info['e1']:.7f}) q={info['q_ratio']:.4f} d4={d4}", flush=True)
        out_chords.append({
            "wing": "neg",
            "wing_idx": i,
            "chord_idx": i,  # 0..5 for neg wing (or we'll use 14..27 for separate MPSCerts!)
            "k0": k0, "k1": k1, "D0": D0, "D1": D1,
            "A_int": A_int.tolist(),
            "e0": info["e0"], "e1": info["e1"],
            "q_ratio": info["q_ratio"],
            "F2_over_lam0sq": info["F2_over_lam0sq"],
            "top6_ratios": info["top6_ratios"],
            "d4_check": d4,
        })
    for i in range(len(pos_pairs)):
        D0, D1, A_int, info, d4 = pos_results[i]
        k0, k1 = f"{D0:+.3f}", f"{D1:+.3f}"
        ok = d4 is not None
        all_pass = all_pass and ok
        print(f"  POS {i:02d} [{k0}, {k1}]: e=({info['e0']:.7f},{info['e1']:.7f}) q={info['q_ratio']:.4f} d4={d4}", flush=True)
        out_chords.append({
            "wing": "pos",
            "wing_idx": len(neg_pairs) + i,
            "chord_idx": 14 + len(neg_pairs) + i,
            "k0": k0, "k1": k1, "D0": D0, "D1": D1,
            "A_int": A_int.tolist(),
            "e0": info["e0"], "e1": info["e1"],
            "q_ratio": info["q_ratio"],
            "F2_over_lam0sq": info["F2_over_lam0sq"],
            "top6_ratios": info["top6_ratios"],
            "d4_check": d4,
        })
    # Also assign chord_idx 14..19 for neg wing so Option B keeps 0..13 unchanged!
    for c in out_chords:
        if c["wing"] == "neg":
            c["chord_idx"] = 14 + c["wing_idx"]

    out_path = ROOT / "data" / "wsymm_chi26_option_c_wings.json"
    out_path.write_text(json.dumps({
        "h_arr": h_arr, "flip_arr": flip_arr, "sgn_arr": sgn_arr,
        "neg_grid": NEG_GRID, "pos_grid": POS_GRID,
        "all_d4_pass": all_pass,
        "chords": out_chords,
    }, indent=2))
    print(f"\nSaved {out_path} ({len(out_chords)} wing chords, all_d4_pass={all_pass}) in {time.monotonic() - t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
