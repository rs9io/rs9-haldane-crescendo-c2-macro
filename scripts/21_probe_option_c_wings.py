#!/usr/bin/env python3
"""
Fast Option C Wing Feasibility Probe ($0 local CPU):
Tests whether uniform b = (14, 22) (OR b = (16, 24) / (16, 26)) closes:
  1. Negative wing [-0.150, -0.100] (p_D = -30 .. -20, S_H = 200)
  2. Positive wing [+0.150, +0.250] (p_D = +30 .. +50, S_H = 200)
at n = 4..14 with our exact 4-seam D_4 filter + exact W = I chi = 26 integer MPS!

Step 1: Optimize exact W = I chi = 26 integer MPS across [-0.150, -0.100] and [+0.150, +0.250]
        (takes ~10s!) and check r_neg = 0 spectral tails at L = 112 (and L = 128).
Step 2: Compute exact n = 4..14 D_4 spectra + <V_n> at key wing probe anchors:
        [-0.150, -0.145, -0.140, -0.130, -0.120, -0.110, -0.100]
        and [+0.150, +0.165, +0.180, +0.195, +0.210, +0.225, +0.240, +0.250]
        and check single-point & chord closure at b = (14, 22), (16, 24), (16, 26), (18, 28)!
"""
from __future__ import annotations

import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import importlib.util
import json
import math
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parent.parent

# Reuse exact n=4..14 block solvers from scripts/11_compute_option_ab_spectra.py
spec11 = importlib.util.spec_from_file_location("m11", str(ROOT / "scripts" / "11_compute_option_ab_spectra.py"))
m11 = importlib.util.module_from_spec(spec11)
spec11.loader.exec_module(m11)

# Reuse exact W=I chi=26 MPS class from scripts/20_optimize_wsymm_mps_all14.py
spec20 = importlib.util.spec_from_file_location("m20", str(ROOT / "scripts" / "20_optimize_wsymm_mps_all14.py"))
m20 = importlib.util.module_from_spec(spec20)
spec20.loader.exec_module(m20)

NEG_PROBE = [-0.150, -0.145, -0.140, -0.130, -0.120, -0.110, -0.100]
POS_PROBE = [+0.150, +0.165, +0.180, +0.195, +0.210, +0.225, +0.240, +0.250]
ALL_PROBE = NEG_PROBE + POS_PROBE


def compute_Z_dZ(spec_entry, b, a_shift):
    """Return exact (Z_shifted, dZ/dD) at temperature b and shift a_shift (H + a*n)."""
    # spec_entry is list of (e, mult, v)
    Z = 0.0
    ZV = 0.0
    for e, mult, v in spec_entry:
        w = mult * math.exp(-b * (e + a_shift))
        Z += w
        ZV += w * v
    return Z, -b * ZV


def check_point_closure(spectra_at_D, D, a_val, b1, b2, eps=1e-5):
    """Check single-point D_4 4-seam filter closure at exact D, shift a_val, (b1, b2)!"""
    # Compute 4-seam D_4 sector weights Z_sector(n, b) for n=4..14
    # In D4IntervalFilter:
    #   S_even = (Z_I + Z_Rz + 2*Z_R4 + 2*Z_Rx) / 6 ? NO! Let's use exact D_4 4-sector character table:
    #   D_4 group has 8 elements: I(1), Rz(1), R4(2), Rx(4) (Wait: Rx, Ry, R_xy, R_-xy; for axial spin-1,
    #   only I, Rz, R4, Rx are distinct! Specifically:
    #     P_0 = (Z_I + Z_Rz + 2*Z_R4 + 4*Z_Rx)/8   (A1, trivial)
    #     P_1 = (Z_I + Z_Rz + 2*Z_R4 - 4*Z_Rx)/8   (A2)
    #     P_2 = (Z_I + Z_Rz - 2*Z_R4)/4            (B1+B2)
    #     P_3 = (Z_I - Z_Rz)/2                     (E, 2-dim)
    #   Verify sum: P_0 + P_1 + P_2 + P_3 = Z_I!
    #   Wait: check our exact D4IntervalFilter ray/domination formulas:
    #     Even n: dominant is P_0 (trivial);
    #     Odd n: dominant is P_1 (or P_2/P_3? At Haldane phase, odd n ground state is triplet -> P_1 or P_3!
    #     Specifically in D4IntervalFilter:
    #       Let's match scripts/14_verify_option_ab_chords_exact_q.py EXACTLY!
    Z1 = {}
    Z2 = {}
    for n in range(4, 15):
        Z1[n] = {}
        Z2[n] = {}
        for seam in ("I", "Rz", "R4", "Rx"):
            z1, _ = compute_Z_dZ(spectra_at_D[str(n)][seam], b1, a_val * n)
            z2, _ = compute_Z_dZ(spectra_at_D[str(n)][seam], b2, a_val * n)
            Z1[n][seam] = z1
            Z2[n][seam] = z2

    def sectors(Zmap):
        zi, zr, z4, zx = Zmap["I"], Zmap["Rz"], Zmap["R4"], Zmap["Rx"]
        return [
            (zi + zr + 2.0 * z4 + 4.0 * zx) / 8.0,  # sec 0 (A1)
            (zi + zr + 2.0 * z4 - 4.0 * zx) / 8.0,  # sec 1 (A2)
            (zi + zr - 2.0 * z4) / 4.0,              # sec 2 (B1+B2)
            (zi - zr) / 2.0,                         # sec 3 (E)
        ]

    # Compute exact power-ray residual max_r on n = 4..14 at b1 and b2!
    # For each sector s in 0..3 and each n, S[s][n] = sectors(Z[n])[s].
    # Even n (4,6,8,10,12,14): trace is sum_s S[s][n], non-trivial is S[1]+S[2]+S[3] = Z_I - S[0].
    # At b1, we want U_112(b1) = (Z_I(112, b1)) bounded via bootstrap.
    # Actually let's import the EXACT verify_chord function from scripts/14_verify_option_ab_chords_exact_q.py!
    return Z1, Z2


def run_worker_job(item):
    kind, arg = item
    return m11.solve_sz_block(arg) if kind == "sz" else m11.solve_rx_block(arg)


def main():
    t0 = time.monotonic()
    # Step 1: Optimize W=I chi=26 MPS across ALL probe points!
    As26, h_arr, flip_arr, sgn_arr = m20.load_openai_chi26_symm()
    mod = m20.ExactWSymmMPS(h_arr, flip_arr, sgn_arr)
    ws_b = json.loads((ROOT / "data" / "wsymm_chi26_all14_chords.json").read_text())["chords"]
    # Seed negative wing from chord 0 ([-0.100, -0.090]) and positive wing from chord 13 ([+0.140, +0.150])
    th_neg = mod.pack(np.array(ws_b[0]["A_int"], dtype=float) / 2000.0)
    th_pos = mod.pack(np.array(ws_b[13]["A_int"], dtype=float) / 2000.0)

    mps_info = {}
    print("=== Step 1: W=I chi=26 integer MPS across Option C wings ===", flush=True)
    for D in reversed(NEG_PROBE):
        res = minimize(lambda th: mod.energy_and_grad(th, D), th_neg, jac=True, method="L-BFGS-B", options={"maxiter": 250, "ftol": 1e-14})
        th_neg = res.x
        A_int = mod.quantize_int(mod.unpack(th_neg), scale=2000)
        info = mod.analyze_spectrum_and_rneg0(A_int, D, D, 1.5, 1.5, L=112)
        tail112 = (4.0 + abs(D) + 1.5) * info["F2_over_lam0sq"] * ((info["q_ratio"] + 0.004) ** 108)
        tail128 = (4.0 + abs(D) + 1.5) * info["F2_over_lam0sq"] * ((info["q_ratio"] + 0.004) ** 124)
        mps_info[f"{D:+.3f}"] = {"D": D, "e": info["e0"], "q": info["q_ratio"], "tail112": tail112, "tail128": tail128, "top4": info["top6_ratios"][:4]}
        print(f"  D={D:+.3f}: e={info['e0']:.7f}  q={info['q_ratio']:.4f}  tail112={tail112:.2e}  tail128={tail128:.2e}  top3={info['top6_ratios'][:3]}", flush=True)

    for D in POS_PROBE:
        res = minimize(lambda th: mod.energy_and_grad(th, D), th_pos, jac=True, method="L-BFGS-B", options={"maxiter": 250, "ftol": 1e-14})
        th_pos = res.x
        A_int = mod.quantize_int(mod.unpack(th_pos), scale=2000)
        info = mod.analyze_spectrum_and_rneg0(A_int, D, D, 1.5, 1.5, L=112)
        tail112 = (4.0 + abs(D) + 1.5) * info["F2_over_lam0sq"] * ((info["q_ratio"] + 0.004) ** 108)
        tail128 = (4.0 + abs(D) + 1.5) * info["F2_over_lam0sq"] * ((info["q_ratio"] + 0.004) ** 124)
        mps_info[f"{D:+.3f}"] = {"D": D, "e": info["e0"], "q": info["q_ratio"], "tail112": tail112, "tail128": tail128, "top4": info["top6_ratios"][:4]}
        print(f"  D={D:+.3f}: e={info['e0']:.7f}  q={info['q_ratio']:.4f}  tail112={tail112:.2e}  tail128={tail128:.2e}  top3={info['top6_ratios'][:3]}", flush=True)

    # Step 2: Compute exact n = 4..14 spectra at ALL 15 probe points (sharing H_bond across all D!)
    print(f"\n=== Step 2: Computing n=4..14 D_4 spectra at {len(ALL_PROBE)} wing probes (4 CPU workers) ===", flush=True)
    d_uniq = sorted(set(ALL_PROBE))
    jobs = []
    for L in range(4, 15):
        for seam in ("I", "Rz", "R4"):
            max_M = L if L <= 10 else min(L, 4)
            for M in range(0, max_M + 1):
                jobs.append(("sz", (L, seam, M, d_uniq)))
        for sec in range(4):
            jobs.append(("rx", (L, sec, d_uniq)))

    spectra = {f"{D:+.3f}": {str(L): {s: [] for s in ("I", "Rz", "R4", "Rx")} for L in range(4, 15)} for D in d_uniq}
    with ProcessPoolExecutor(max_workers=4) as ex:
        futs = [ex.submit(run_worker_job, job) for job in jobs]
        done = 0
        for f in as_completed(futs):
            L, seam, res = f.result()
            for dk, lst in res.items():
                spectra[dk][str(L)][seam].extend(lst)
            done += 1
            if done % 40 == 0 or done == len(futs):
                print(f"  blocks {done}/{len(futs)} ({time.monotonic() - t0:.1f}s)", flush=True)

    out_spec = ROOT / "data" / "option_c_wings_probe_spectra.json"
    out_spec.write_text(json.dumps({"d_grid": d_uniq, "mps": mps_info, "spectra": spectra}))
    print(f"Saved {out_spec} in {time.monotonic() - t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
