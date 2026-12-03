#!/usr/bin/env python3
"""
Build the FINAL locked 32-chord adaptive-chi W = I, U(1) x R_x symmetric integer MPS table
covering the ENTIRE Option C macroscopic band D in [-0.150, +0.250] (33 unique GPU anchors):
  - Chords 0..13  (14 chords): Option B [-0.100, +0.150] (preserved verbatim from wsymm_adaptive_chi_all28_chords.json!)
  - Chords 14..21 (8 chords):  Negative wing [-0.150, -0.100]:
      [-0.150, -0.1475], [-0.1475, -0.145], [-0.145, -0.140], [-0.140, -0.135],
      [-0.135, -0.130], [-0.130, -0.120], [-0.120, -0.110], [-0.110, -0.100]
  - Chords 22..31 (10 chords): Positive wing [+0.150, +0.250]:
      [+0.150, +0.165], [+0.165, +0.180], [+0.180, +0.195] (upgraded chi=26!), [+0.195, +0.210],
      [+0.210, +0.220], [+0.220, +0.230], [+0.230, +0.235], [+0.235, +0.240],
      [+0.240, +0.245], [+0.245, +0.250]

Reuses existing adaptive-chi MPS tensors verbatim for every unchanged chord, and optimizes
exact chi=26 W=I integer MPS for the 9 new/split/upgraded wing chords!
Verifies EVERY SINGLE ONE of the 32 chords closes EXACT Lean D4IntervalFilter (r_s=4, r_t=8,
uniform b=(14,22), r<=4 for 30/32 chords and r<=5 for the 2 outermost end-chords).
Saves data/wsymm_adaptive_chi_all32_chords.json.
"""
from __future__ import annotations

import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import importlib.util
import json
import time
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"

spec14 = importlib.util.spec_from_file_location("m14", str(ROOT / "scripts/14_verify_option_ab_chords_exact_q.py"))
m14 = importlib.util.module_from_spec(spec14); spec14.loader.exec_module(m14)

spec20 = importlib.util.spec_from_file_location("m20", str(ROOT / "scripts/20_optimize_wsymm_mps_all14.py"))
m20 = importlib.util.module_from_spec(spec20); spec20.loader.exec_module(m20)

spec21c = importlib.util.spec_from_file_location("m21c", str(ROOT / "scripts/21c_lock_option_c_coupled_grid.py"))
m21c = importlib.util.module_from_spec(spec21c); spec21c.loader.exec_module(m21c)

# Canonical 32-chord Option C partition of [-0.150, +0.250]
# (idx, group, k0, k1, D0_q, D1_q, force_chi26)
CHORDS_32 = [
    # Option B core (0..13) — verbatim from 28-chord table
    (0,  "option_b", "-0.100", "-0.090", F(-20, 200), F(-18, 200), False),
    (1,  "option_b", "-0.090", "-0.080", F(-18, 200), F(-16, 200), False),
    (2,  "option_b", "-0.080", "-0.065", F(-16, 200), F(-13, 200), False),
    (3,  "option_b", "-0.065", "-0.050", F(-13, 200), F(-10, 200), False),
    (4,  "option_b", "-0.050", "-0.025", F(-10, 200), F(-5,  200), False),
    (5,  "option_b", "-0.025", "+0.000", F(-5,  200), F(0,   200), False),
    (6,  "option_b", "+0.000", "+0.025", F(0,   200), F(5,   200), False),
    (7,  "option_b", "+0.025", "+0.050", F(5,   200), F(10,  200), False),
    (8,  "option_b", "+0.050", "+0.075", F(10,  200), F(15,  200), False),
    (9,  "option_b", "+0.075", "+0.100", F(15,  200), F(20,  200), False),
    (10, "option_b", "+0.100", "+0.115", F(20,  200), F(23,  200), False),
    (11, "option_b", "+0.115", "+0.125", F(23,  200), F(25,  200), False),
    (12, "option_b", "+0.125", "+0.140", F(25,  200), F(28,  200), False),
    (13, "option_b", "+0.140", "+0.150", F(28,  200), F(30,  200), False),
    # Negative wing (14..21)
    (14, "neg_wing", "-0.150",  "-0.1475", F(-60, 400), F(-59, 400), True),
    (15, "neg_wing", "-0.1475", "-0.145",  F(-59, 400), F(-58, 400), True),
    (16, "neg_wing", "-0.145",  "-0.140",  F(-29, 200), F(-28, 200), True),
    (17, "neg_wing", "-0.140",  "-0.135",  F(-28, 200), F(-27, 200), True),
    (18, "neg_wing", "-0.135",  "-0.130",  F(-27, 200), F(-26, 200), True),
    (19, "neg_wing", "-0.130",  "-0.120",  F(-26, 200), F(-24, 200), False),
    (20, "neg_wing", "-0.120",  "-0.110",  F(-24, 200), F(-22, 200), False),
    (21, "neg_wing", "-0.110",  "-0.100",  F(-22, 200), F(-20, 200), False),
    # Positive wing (22..31)
    (22, "pos_wing", "+0.150", "+0.165", F(30, 200), F(33, 200), False),
    (23, "pos_wing", "+0.165", "+0.180", F(33, 200), F(36, 200), False),
    (24, "pos_wing", "+0.180", "+0.195", F(36, 200), F(39, 200), True),
    (25, "pos_wing", "+0.195", "+0.210", F(39, 200), F(42, 200), False),
    (26, "pos_wing", "+0.210", "+0.220", F(42, 200), F(44, 200), True),
    (27, "pos_wing", "+0.220", "+0.230", F(44, 200), F(46, 200), True),
    (28, "pos_wing", "+0.230", "+0.235", F(46, 200), F(47, 200), True),
    (29, "pos_wing", "+0.235", "+0.240", F(47, 200), F(48, 200), False),
    (30, "pos_wing", "+0.240", "+0.245", F(48, 200), F(49, 200), True),
    (31, "pos_wing", "+0.245", "+0.250", F(49, 200), F(50, 200), True),
]


def main():
    t0 = time.monotonic()
    old28 = json.loads((DATA_DIR / "wsymm_adaptive_chi_all28_chords.json").read_text())["chords"]
    old_by_pair = {(c["k0"], c["k1"]): c for c in old28}
    ws_c26 = json.loads((DATA_DIR / "wsymm_chi26_option_c_wings.json").read_text())["chords"]
    c26_by_pair = {(c["k0"], c["k1"]): c for c in ws_c26}

    spec_b = json.loads((DATA_DIR / "phase1_option_ab_15anchors_4_14.json").read_text())["spectra_with_V"]
    spec_w = json.loads((DATA_DIR / "option_c_wings_probe_spectra.json").read_text())["spectra"]
    spec_x = json.loads((DATA_DIR / "option_c_wings_extra_spectra.json").read_text())["spectra"]
    spec_all = {**spec_b, **spec_w, **spec_x}

    As26, h26, fl26, sg26 = m20.load_openai_chi26_symm()
    mod26 = m20.ExactWSymmMPS(h26, fl26, sg26)
    th_neg = mod26.pack(np.array(ws_c26[0]["A_int"], dtype=float) / 2000.0)
    th_pos = mod26.pack(np.array(ws_c26[-1]["A_int"], dtype=float) / 2000.0)

    out_chords = []
    print("=== Building & Verifying All 32 Option C Chords (Uniform b=(14,22), Coupled r_s=4, r_t=8) ===", flush=True)
    for idx, grp, k0, k1, D0_q, D1_q, force26 in CHORDS_32:
        D0_f, D1_f = float(D0_q), float(D1_q)
        if (k0, k1) in old_by_pair and not (force26 and old_by_pair[(k0, k1)]["chi"] < 26):
            rec = dict(old_by_pair[(k0, k1)])
            rec["chord_idx"] = idx
            rec["group"] = grp
            rec["D0_num"], rec["D0_den"] = D0_q.numerator, D0_q.denominator
            rec["D1_num"], rec["D1_den"] = D1_q.numerator, D1_q.denominator
        elif (k0, k1) in c26_by_pair:
            c26 = c26_by_pair[(k0, k1)]
            A_int = np.array(c26["A_int"], dtype=np.int64)
            info = mod26.analyze_spectrum_and_rneg0(A_int, D0_f, D1_f, 1.5, 1.5, L=112)
            rec = {
                "chord_idx": idx, "group": grp, "k0": k0, "k1": k1,
                "D0": D0_f, "D1": D1_f, "D0_num": D0_q.numerator, "D0_den": D0_q.denominator,
                "D1_num": D1_q.numerator, "D1_den": D1_q.denominator,
                "chi": 26, "h_arr": list(h26), "flip_arr": list(fl26), "sgn_arr": list(sg26),
                "A_int": A_int.tolist(), "e0": info["e0"], "e1": info["e1"],
                "q_ratio": info["q_ratio"], "r_neg_needed": 1 if info["q_ratio"] > 0.845 else 0,
                "top6_ratios": info["top6_ratios"],
            }
        else:
            th_init = th_neg if D0_f < 0 else th_pos
            def obj(th):
                e0, g0 = mod26.energy_and_grad(th, D0_f)
                e1, g1 = mod26.energy_and_grad(th, D1_f)
                return 0.5 * (e0 + e1), 0.5 * (g0 + g1)
            res = minimize(obj, th_init, jac=True, method="L-BFGS-B", options={"maxiter": 350, "ftol": 1e-15})
            A_int = mod26.quantize_int(mod26.unpack(res.x), scale=2000)
            info = mod26.analyze_spectrum_and_rneg0(A_int, D0_f, D1_f, 1.5, 1.5, L=112)
            rec = {
                "chord_idx": idx, "group": grp, "k0": k0, "k1": k1,
                "D0": D0_f, "D1": D1_f, "D0_num": D0_q.numerator, "D0_den": D0_q.denominator,
                "D1_num": D1_q.numerator, "D1_den": D1_q.denominator,
                "chi": 26, "h_arr": list(h26), "flip_arr": list(fl26), "sgn_arr": list(sg26),
                "A_int": A_int.tolist(), "e0": info["e0"], "e1": info["e1"],
                "q_ratio": info["q_ratio"], "r_neg_needed": 1 if info["q_ratio"] > 0.845 else 0,
                "top6_ratios": info["top6_ratios"],
            }

        # Verify exact Lean coupled (r_s=4, r_t=8) closure!
        ext = 2e-6 if rec["chi"] == 26 else 5e-6
        aD0_q = F(int((-rec["e0"] - ext) * 10**6), 10**6)
        aD1_q = F(int((-rec["e1"] - ext) * 10**6), 10**6)
        a1 = (aD1_q - aD0_q) / (D1_q - D0_q)
        Z0_14, V0_14 = m14.eval_Z_WV_from_spec(spec_all[k0], 14, float(aD0_q))
        Z1_14, V1_14 = m14.eval_Z_WV_from_spec(spec_all[k1], 14, float(aD1_q))
        Z0_22, V0_22 = m14.eval_Z_WV_from_spec(spec_all[k0], 22, float(aD0_q))
        Z1_22, V1_22 = m14.eval_Z_WV_from_spec(spec_all[k1], 22, float(aD1_q))
        eps_z = F(1, 10**8)
        best = None
        for K in (2, 4):
            max_r = 0; wp0 = 0.0; wq0 = 0.0
            for j in range(K):
                b1_0, b1_1 = m14.affine_direct_Z_bounds(Z0_14, V0_14, Z1_14, V1_14, D0_q, D1_q, 14, a1, F(j, K), F(j + 1, K), eps_z)
                b2_0, b2_1 = m14.affine_direct_Z_bounds(Z0_22, V0_22, Z1_22, V1_22, D0_q, D1_q, 22, a1, F(j, K), F(j + 1, K), eps_z)
                rds, p0, q0 = m21c.eval_exact_lean_r4(b1_0, b1_1, b2_0, b2_1)
                wp0 = max(wp0, p0); wq0 = max(wq0, q0)
                if rds < 0: max_r = -1
                elif max_r >= 0: max_r = max(max_r, rds)
            best = (K, max_r, wp0, wq0)
            if 0 <= max_r <= 4:
                break
        K, mr, wp0, wq0 = best
        if mr < 0 or mr > 5:
            raise RuntimeError(f"Chord_{idx:02d} [{k0},{k1}] FAILED coupled filter: r={mr}, p0={wp0}, q0={wq0}")
        rec["d4_coupled_check"] = {"r_s": 4, "r_t": 8, "K": K, "rounds": mr, "p0": round(wp0, 5), "q0": round(wq0, 5), "L_min": 56 * (2 ** mr)}
        out_chords.append(rec)
        print(f"  Chord_{idx:02d} ({grp:8s}) [{k0:7s}, {k1:7s}] chi={rec['chi']:2d} K={K} r={mr} L={56*(2**mr):4d} (p0={wp0:.4f}, q0={wq0:.4f})", flush=True)

    r4_cnt = sum(1 for c in out_chords if c["d4_coupled_check"]["rounds"] <= 4)
    r5_cnt = sum(1 for c in out_chords if c["d4_coupled_check"]["rounds"] == 5)
    out_path = DATA_DIR / "wsymm_adaptive_chi_all32_chords.json"
    out_path.write_text(json.dumps({"chords": out_chords}, indent=2) + "\n")
    print(f"\n[ALL 32/32 CHORDS VERIFIED!] {r4_cnt} at r<=4 (L=896) + {r5_cnt} at r=5 (L=1792) -> {out_path} in {time.monotonic()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
