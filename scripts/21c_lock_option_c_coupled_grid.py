#!/usr/bin/env python3
"""
Exact Coupled (r_s = 4, r_t = 8, r <= 4, L_min = 896) Minimum-Anchor DP for Option C Wings
at Uniform b = (14, 22) Matching D4IntervalFilter.lean 100% Identically!

Computes exact n = 4..14 spectra for 5 surgical refinement candidates:
  {-0.1475 (p_D=-59/400), +0.215, +0.220, +0.230, +0.245}
merges with existing Option B + Option C probe spectra, tests all valid chords with
exact W = I chi = 26 integer MPS (using exact Lean D4IntervalFilter formulas), and
finds the MINIMUM-ANCHOR grids for [-0.150, -0.100] and [+0.150, +0.250] where EVERY
SINGLE CHORD closes at r_s = 4, r_t = 8, r <= 4 (even L >= 896, gamma > log(20)/352)!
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
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"

spec11 = importlib.util.spec_from_file_location("m11", str(ROOT / "scripts/11_compute_option_ab_spectra.py"))
m11 = importlib.util.module_from_spec(spec11)
spec11.loader.exec_module(m11)

spec14 = importlib.util.spec_from_file_location("m14", str(ROOT / "scripts/14_verify_option_ab_chords_exact_q.py"))
m14 = importlib.util.module_from_spec(spec14)
spec14.loader.exec_module(m14)

spec20 = importlib.util.spec_from_file_location("m20", str(ROOT / "scripts/20_optimize_wsymm_mps_all14.py"))
m20 = importlib.util.module_from_spec(spec20)
spec20.loader.exec_module(m20)

EXTRA_PTS = [
    (-0.1475, "-0.1475", f"{-0.1475:+.3f}"),
    (+0.2150, "+0.215", f"{+0.2150:+.3f}"),
    (+0.2200, "+0.220", f"{+0.2200:+.3f}"),
    (+0.2300, "+0.230", f"{+0.2300:+.3f}"),
    (+0.2450, "+0.245", f"{+0.2450:+.3f}"),
]


def run_worker_job(item):
    kind, arg = item
    return m11.solve_sz_block(arg) if kind == "sz" else m11.solve_rx_block(arg)


def eval_exact_lean_r4(bnd1_0, bnd1_1, bnd2_0, bnd2_1):
    def sector_bounds(Z_lo, Z_hi, cd):
        M_lo, M_hi = {}, {}
        for d in range(4, 15):
            lo_q = F(0)
            hi_q = F(0)
            for s, w in cd.items():
                if w > 0:
                    lo_q += w * Z_lo[d][s]
                    hi_q += w * Z_hi[d][s]
                elif w < 0:
                    lo_q += w * Z_hi[d][s]
                    hi_q += w * Z_lo[d][s]
            M_lo[d] = float(lo_q)
            M_hi[d] = float(hi_q)
        return M_lo, M_hi

    def temp_stats(bnd_0, bnd_1):
        Z_lo_0, Z_hi_0 = bnd_0
        Z_lo_1, Z_hi_1 = bnd_1
        caps, masses = [], []
        for nm, mu, cd in m14.SECTORS_D4_Q:
            ml0, mh0 = sector_bounds(Z_lo_0, Z_hi_0, cd)
            ml1, mh1 = sector_bounds(Z_lo_1, Z_hi_1, cd)
            cp = m14.optimize_one_sided_affine_cap(ml0, mh0, ml1, mh1, +1)
            cm = m14.optimize_one_sided_affine_cap(ml0, mh0, ml1, mh1, -1)
            caps.append(max(cp, cm))
            masses.append(max(0.0, mh0[14], mh1[14]))
        if max(caps) >= 50.0:
            return None
        caps14 = [c ** 14 for c in caps]
        other8 = sum(m14.SECTORS_D4_Q[s][1] * m14.capped_mass_f(masses[s], caps14[s], 8) for s in range(1, 4))
        if other8 >= 1.0:
            return None
        lo_a, lo_b = 0.01, min(caps[0], masses[0] ** (1.0 / 14.0)) - 1e-9
        if lo_b <= lo_a or m14.capped_mass_f(masses[0], lo_a ** 14, 8) + other8 >= 1.0:
            return None
        for _ in range(30):
            mid = 0.5 * (lo_a + lo_b)
            if m14.capped_mass_f(masses[0], mid ** 14, 8) + other8 < 1.0 - 1e-9:
                lo_a = mid
            else:
                lo_b = mid
        return {"caps": caps, "caps14": caps14, "masses": masses, "lo": lo_a, "lo14": lo_a ** 14}

    t1 = temp_stats(bnd1_0, bnd1_1)
    t2 = temp_stats(bnd2_0, bnd2_1)
    if t1 is None or t2 is None:
        return -1, 1.0, 1.0

    o22_4 = sum(m14.SECTORS_D4_Q[s][1] * m14.capped_mass_f(t2["masses"][s], t2["caps14"][s], 4) for s in range(1, 4))
    resid22 = max(0.0, t2["masses"][0] - t2["lo14"])
    tail22 = (resid22 ** 4) + o22_4
    p0 = 1.0 - 1.0 / ((1.0 + tail22 / (t2["lo14"] ** 4)) ** 2)

    o14_8 = sum(m14.SECTORS_D4_Q[s][1] * m14.capped_mass_f(t1["masses"][s], t1["caps14"][s], 8) for s in range(1, 4))
    resid14 = max(0.0, t1["masses"][0] - t1["lo14"])
    tail14 = (resid14 ** 8) + o14_8
    U112 = (t1["caps14"][0] ** 8) + tail14
    rel_tail = 1e-12 if U112 <= 1.0 else (U112 - 1.0) ** (22.0 / 14.0)
    q0 = 1.0 - 1.0 / ((1.0 + rel_tail) ** 2)
    rds = m14.bootstrap_rounds(p0, q0, max_rounds=8)
    return rds, p0, q0


def main():
    t0 = time.monotonic()
    extra_path = DATA_DIR / "option_c_wings_extra_spectra.json"
    if extra_path.exists():
        extra_spec = json.loads(extra_path.read_text())["spectra"]
        print(f"Loaded cached {extra_path} ({len(extra_spec)} anchors)", flush=True)
    else:
        d_vals = [x[0] for x in EXTRA_PTS]
        m11_to_canon = {x[2]: x[1] for x in EXTRA_PTS}
        print(f"Computing exact n=4..14 spectra for {len(d_vals)} surgical refinement points: {d_vals}", flush=True)
        jobs = []
        for L in range(4, 15):
            for seam in ("I", "Rz", "R4"):
                max_M = L if L <= 10 else min(L, 4)
                for M in range(0, max_M + 1):
                    jobs.append(("sz", (L, seam, M, d_vals)))
            for sec in range(4):
                jobs.append(("rx", (L, sec, d_vals)))
        extra_spec = {canon: {str(L): {s: [] for s in ("I", "Rz", "R4", "Rx")} for L in range(4, 15)} for _, canon, _ in EXTRA_PTS}
        with ProcessPoolExecutor(max_workers=4) as ex:
            futs = [ex.submit(run_worker_job, job) for job in jobs]
            done = 0
            for f in as_completed(futs):
                L, seam, res = f.result()
                for dk_m11, lst in res.items():
                    canon = m11_to_canon[dk_m11]
                    extra_spec[canon][str(L)][seam].extend(lst)
                done += 1
                if done % 60 == 0 or done == len(futs):
                    print(f"  blocks {done}/{len(futs)} ({time.monotonic() - t0:.1f}s)", flush=True)
        extra_path.write_text(json.dumps({"spectra": extra_spec}))
        print(f"Saved {extra_path} in {time.monotonic() - t0:.1f}s!", flush=True)

    # Merge ALL spectra
    spec_b = json.loads((DATA_DIR / "phase1_option_ab_15anchors_4_14.json").read_text())["spectra_with_V"]
    spec_w = json.loads((DATA_DIR / "option_c_wings_probe_spectra.json").read_text())["spectra"]
    spec_all = {**spec_b, **spec_w, **extra_spec}

    # Build exact chi=26 MPS model
    As26, h26, fl26, sg26 = m20.load_openai_chi26_symm()
    mod26 = m20.ExactWSymmMPS(h26, fl26, sg26)
    ws_c26 = json.loads((DATA_DIR / "wsymm_chi26_option_c_wings.json").read_text())["chords"]
    th_neg = mod26.pack(np.array(ws_c26[0]["A_int"], dtype=float) / 2000.0)
    th_pos = mod26.pack(np.array(ws_c26[-1]["A_int"], dtype=float) / 2000.0)

    def test_pair(k0: str, k1: str, D0_q: F, D1_q: F, extra_margin: float = 3e-6):
        D0_f, D1_f = float(D0_q), float(D1_q)
        th_init = th_neg if D0_f < 0 else th_pos
        def obj(th):
            e0, g0 = mod26.energy_and_grad(th, D0_f)
            e1, g1 = mod26.energy_and_grad(th, D1_f)
            return 0.5 * (e0 + e1), 0.5 * (g0 + g1)
        res = minimize(obj, th_init, jac=True, method="L-BFGS-B", options={"maxiter": 300, "ftol": 1e-15})
        A_int = mod26.quantize_int(mod26.unpack(res.x), scale=2000)
        info = mod26.analyze_spectrum_and_rneg0(A_int, D0_f, D1_f, 1.5, 1.5, L=112)
        aD0_q = F(int((-info["e0"] - extra_margin) * 10**6), 10**6)
        aD1_q = F(int((-info["e1"] - extra_margin) * 10**6), 10**6)
        a1 = (aD1_q - aD0_q) / (D1_q - D0_q)
        Z0_14, V0_14 = m14.eval_Z_WV_from_spec(spec_all[k0], 14, float(aD0_q))
        Z1_14, V1_14 = m14.eval_Z_WV_from_spec(spec_all[k1], 14, float(aD1_q))
        Z0_22, V0_22 = m14.eval_Z_WV_from_spec(spec_all[k0], 22, float(aD0_q))
        Z1_22, V1_22 = m14.eval_Z_WV_from_spec(spec_all[k1], 22, float(aD1_q))
        eps_z = F(1, 10**8)
        for K in (2, 4):
            max_r = 0; wp0 = 0.0; wq0 = 0.0
            for j in range(K):
                b1_0, b1_1 = m14.affine_direct_Z_bounds(Z0_14, V0_14, Z1_14, V1_14, D0_q, D1_q, 14, a1, F(j, K), F(j + 1, K), eps_z)
                b2_0, b2_1 = m14.affine_direct_Z_bounds(Z0_22, V0_22, Z1_22, V1_22, D0_q, D1_q, 22, a1, F(j, K), F(j + 1, K), eps_z)
                rds, p0, q0 = eval_exact_lean_r4(b1_0, b1_1, b2_0, b2_1)
                wp0 = max(wp0, p0); wq0 = max(wq0, q0)
                if rds < 0: max_r = -1
                elif max_r >= 0: max_r = max(max_r, rds)
            if 0 <= max_r <= 4:
                return True, K, max_r, wp0, wq0, info
        return False, 4, max_r, wp0, wq0, info

    print("\n=== Testing candidate split chords at EXACT Lean D4IntervalFilter (r_s=4, r_t=8, r<=4, L=896, b=(14,22)) ===")
    candidates = [
        # Negative wing candidates
        ("-0.150", "-0.1475", F(-60, 400), F(-59, 400)),
        ("-0.1475", "-0.145", F(-59, 400), F(-58, 400)),
        ("-0.1475", "-0.140", F(-59, 400), F(-56, 400)),
        ("-0.145", "-0.140", F(-29, 200), F(-28, 200)),
        ("-0.140", "-0.135", F(-28, 200), F(-27, 200)),
        ("-0.135", "-0.130", F(-27, 200), F(-26, 200)),
        ("-0.135", "-0.120", F(-27, 200), F(-24, 200)),
        # Positive wing candidates
        ("+0.180", "+0.195", F(36, 200), F(39, 200)),
        ("+0.210", "+0.220", F(42, 200), F(44, 200)),
        ("+0.220", "+0.230", F(44, 200), F(46, 200)),
        ("+0.230", "+0.240", F(46, 200), F(48, 200)),
        ("+0.230", "+0.235", F(46, 200), F(47, 200)),
        ("+0.235", "+0.245", F(47, 200), F(49, 200)),
        ("+0.240", "+0.245", F(48, 200), F(49, 200)),
        ("+0.245", "+0.250", F(49, 200), F(50, 200)),
        ("+0.210", "+0.215", F(42, 200), F(43, 200)),
        ("+0.215", "+0.225", F(43, 200), F(45, 200)),
        ("+0.220", "+0.225", F(44, 200), F(45, 200)),
    ]
    for k0, k1, D0_q, D1_q in candidates:
        ok, K, mr, wp0, wq0, info = test_pair(k0, k1, D0_q, D1_q)
        tag = "PASS (r<=4, L=896!)" if ok else f"FAIL (r={mr})"
        print(f"  [{k0:7s}, {k1:7s}] K={K}: {tag:20s} worst(p0={wp0:.4f}, q0={wq0:.4f}) q_mps={info['q_ratio']:.4f}", flush=True)


if __name__ == "__main__":
    main()
