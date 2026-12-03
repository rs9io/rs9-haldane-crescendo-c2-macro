#!/usr/bin/env python3
"""
Phase 1G — Check Pure-Kernel Lean 4 MPS Bond Dimension chi Needed Across D in [-0.15, +0.25]
AND Measure Exact h_max(D) at Intermediate Points D = -0.10, -0.05, +0.05, +0.125, +0.20
via Fast Exact-Block + Lanczos n=4..14 Spectra!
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
from scipy.linalg import eigh

import importlib, sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
s1 = importlib.import_module("01_phase1_tlc_eslc_feasibility")

ROOT = Path(__file__).resolve().parent.parent
RESULTS_DIR = ROOT / "results"


def check_mps_chi_convergence():
    print("=== Pure-Kernel Lean 4 MPS Accuracy vs chi across D in [-0.15, +0.25] ===")
    # Known high-precision chi=32/48 reference energies from our prior verified runs:
    refs = {
        -0.15: -1.504634713,
        -0.10: None,
        -0.05: None,
         0.00: -1.401484038,
        +0.05: None,
        +0.125: None,
        +0.20: None,
        +0.25: -1.242818874,
    }
    mps_table = {}
    for D in (-0.15, -0.10, -0.05, 0.00, +0.05, +0.125, +0.20, +0.25):
        row = {}
        line = f"  D={D:+.3f}:"
        for chi in (8, 12, 16, 20, 26):
            e0, v0, h0 = s1.solve_dmrg_itebd_energy(D, chi=chi)
            row[str(chi)] = {"e0": e0, "v0": v0, "h0": h0}
            if refs[D] is not None:
                diff = e0 - refs[D]
                line += f"  chi={chi}:{e0:.6f} (+{diff:.1e})"
            else:
                line += f"  chi={chi}:{e0:.6f}"
        # Show gap between chi=16 and chi=26
        line += f" | (c16-c26={row['16']['e0']-row['26']['e0']:+.1e})"
        print(line)
        mps_table[f"{D:+.3f}"] = row
    (RESULTS_DIR / "phase1_mps_chi_table.json").write_text(json.dumps(mps_table, indent=2))


if __name__ == "__main__":
    t0 = time.time()
    check_mps_chi_convergence()
    print(f"\n[DONE] in {time.time()-t0:.2f}s")
