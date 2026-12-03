#!/usr/bin/env python3
"""Add the 2 Option C refinement anchors (-0.135, +0.235) to data/option_c_wings_probe_spectra.json."""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import importlib
import importlib.util
import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
m11 = importlib.import_module("11_compute_option_ab_spectra")
m20 = importlib.import_module("20_optimize_wsymm_mps_all14")


def run_job(item):
    kind, arg = item
    return m11.solve_sz_block(arg) if kind == "sz" else m11.solve_rx_block(arg)


def main():
    EXTRA = [-0.135, +0.235]
    probe_path = ROOT / "data" / "option_c_wings_probe_spectra.json"
    db = json.loads(probe_path.read_text())
    t0 = time.monotonic()

    As26, h_arr, flip_arr, sgn_arr = m20.load_openai_chi26_symm()
    mod = m20.ExactWSymmMPS(h_arr, flip_arr, sgn_arr)
    ws_b = json.loads((ROOT / "data" / "wsymm_chi26_all14_chords.json").read_text())["chords"]
    for D, seed_idx in [(-0.135, 0), (+0.235, 13)]:
        th = mod.pack(np.array(ws_b[seed_idx]["A_int"], dtype=float) / 2000.0)
        res = minimize(lambda x: mod.energy_and_grad(x, D), th, jac=True, method="L-BFGS-B", options={"maxiter": 250, "ftol": 1e-14})
        A_int = mod.quantize_int(mod.unpack(res.x), scale=2000)
        info = mod.analyze_spectrum_and_rneg0(A_int, D, D, 1.5, 1.5, L=112)
        db["mps"][f"{D:+.3f}"] = {"D": D, "e": info["e0"], "q": info["q_ratio"], "top4": info["top6_ratios"][:4]}
        print(f"MPS D={D:+.3f}: e={info['e0']:.7f} q={info['q_ratio']:.4f}", flush=True)

    jobs = []
    for L in range(4, 15):
        for seam in ("I", "Rz", "R4"):
            max_M = L if L <= 10 else min(L, 4)
            for M in range(0, max_M + 1):
                jobs.append(("sz", (L, seam, M, EXTRA)))
        for sec in range(4):
            jobs.append(("rx", (L, sec, EXTRA)))

    for D in EXTRA:
        dk = f"{D:+.3f}"
        db["spectra"][dk] = {str(L): {s: [] for s in ("I", "Rz", "R4", "Rx")} for L in range(4, 15)}
        if D not in db["d_grid"]:
            db["d_grid"].append(D)
    db["d_grid"].sort()

    with ProcessPoolExecutor(max_workers=4) as ex:
        futs = [ex.submit(run_job, j) for j in jobs]
        done = 0
        for f in as_completed(futs):
            L, seam, res = f.result()
            for dk, lst in res.items():
                db["spectra"][dk][str(L)][seam].extend(lst)
            done += 1
            if done % 68 == 0 or done == len(futs):
                print(f"  extra blocks {done}/{len(futs)} ({time.monotonic() - t0:.1f}s)", flush=True)

    probe_path.write_text(json.dumps(db))
    print(f"Updated {probe_path} with -0.135 & +0.235 in {time.monotonic() - t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
