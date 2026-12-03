#!/usr/bin/env python3
"""
Phase 1H — Fine (b_1, b_2) + Exact Multi-Rank LP/SOS + One-Sided Interval Test at D = -0.15, 0.00, +0.25
AND check exact D = +0.125 n_max = 12 vs n_max = 14 (and check if b=(13,26) works across [-0.08, +0.15]!).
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
from scipy.optimize import linprog

import importlib, sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
s5 = importlib.import_module("05_phase1_opt_temps_across_phase")


def main():
    t0 = time.time()
    s412 = json.loads((Path(__file__).resolve().parents[2] / "rs9-haldane-extension/data/spectra_4_12.json").read_text())
    s1314 = json.loads((Path(__file__).resolve().parents[2] / "rs9-haldane-extension/data/spectra_13_14.json").read_text())
    s_d0 = json.loads((Path(__file__).resolve().parents[2] / "rs9-haldane-crescendo-d0/data/spectra_d0_octahedral_4_14.json").read_text())["spectra"]

    # Check fine (b1, b2) grid at D = -0.15, D = 0.00, D = +0.25 with r = (4, 8) and (3, 6) and (2, 4)
    # Specifically test HIGHER b2 (24..34) and LOWER b1 (11..16)!
    fine_cands = []
    for b1 in (11.0, 12.0, 13.0, 14.0, 15.0, 16.0):
        for b2 in (18.0, 20.0, 22.0, 24.0, 26.0, 28.0, 30.0, 32.0):
            if b2 >= b1 + 4.0:
                fine_cands.append((b1, b2, 4, 8))
    for b1 in (11.0, 12.0, 13.0, 14.0):
        for b2 in (15.0, 18.0, 21.0, 24.0):
            if b2 >= b1:
                fine_cands.append((b1, b2, 2, 4))

    for label, spec, a_sh, chi_v in [
        ("D = -0.15", {**{str(n): s412["-0.15"][str(n)] for n in range(4, 13)}, **{str(n): s1314["-0.15"][str(n)] for n in (13, 14)}}, 1.504634, 0.322),
        ("D =  0.00", s_d0, 700741.0 / 500000.0, 0.305),
        ("D = +0.25", {**{str(n): s412["0.25"][str(n)] for n in range(4, 13)}, **{str(n): s1314["0.25"][str(n)] for n in (13, 14)}}, 1.242818, 0.241),
    ]:
        h_best, cfg = s5.find_hmax_for_spec(spec, a_sh, chi_v, fine_cands)
        print(f"  {label}: BEST h_max = {h_best:.5f} at b=({cfg[0]:.0f},{cfg[1]:.0f}), r=({cfg[2]},{cfg[3]}) [center rds={cfg[4]}, p0={cfg[5]:.4f}, q0={cfg[6]:.4f}]")

    # ALSO test ONE UNIFORM PAIR b = (14, 24) and b = (14, 22) and b = (15, 24) across ALL 3 points simultaneously!
    print("\n=== Single Uniform (b1, b2) Pair Across ALL 3 Anchors (-0.15, 0.00, +0.25) ===")
    for b1, b2 in [(13.0, 22.0), (14.0, 22.0), (14.0, 24.0), (14.0, 26.0), (15.0, 24.0), (15.0, 26.0)]:
        row = f"  b=({b1:.0f},{b2:.0f}):"
        for label, spec, a_sh, chi_v in [
            ("-0.15", {**{str(n): s412["-0.15"][str(n)] for n in range(4, 13)}, **{str(n): s1314["-0.15"][str(n)] for n in (13, 14)}}, 1.504634, 0.322),
            ("0.00", s_d0, 700741.0 / 500000.0, 0.305),
            ("+0.25", {**{str(n): s412["0.25"][str(n)] for n in range(4, 13)}, **{str(n): s1314["0.25"][str(n)] for n in (13, 14)}}, 1.242818, 0.241),
        ]:
            h_b, cfg = s5.find_hmax_for_spec(spec, a_sh, chi_v, [(b1, b2, 4, 8)])
            row += f"  {label}:h={h_b:.5f}" if cfg else f"  {label}:FAIL"
        print(row)
    print(f"\n[DONE] in {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
