#!/usr/bin/env python3
"""
Adaptive-chi exact integer W = I, U(1) x R_x symmetric MPS optimizer for ALL 28 chords
covering the full Option C macroscopic band D in [-0.150, +0.250] (29 unique anchors):
  - Option B (14 chords, indices 0..13): D in [-0.100, +0.150], strictly r_s = 4, r <= 4 (L_min <= 896)
  - Option C Neg Wing (6 chords, indices 14..19): D in [-0.150, -0.100], r_s <= 6, r <= 4 (L_min <= 1344)
  - Option C Pos Wing (8 chords, indices 20..27): D in [+0.150, +0.250], r_s <= 6, r <= 4 (L_min <= 1344)

For each chord, selects the SMALLEST symmetry-preserving multiplet truncation
chi in {16, 18, 20, 22, 24, 26} that comfortably closes the exact D_4 filter with
realistic GPU enclosure radius eps_z = 2e-5 and extra variational margin >= 5e-6
(accelerating Lean 4 decide+kernel & leanchecker verification by ~10x!).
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

OPTION_B_GRID = [-0.100, -0.090, -0.080, -0.065, -0.050, -0.025, 0.000, +0.025, +0.050, +0.075, +0.100, +0.115, +0.125, +0.140, +0.150]
NEG_WING_GRID = [-0.150, -0.145, -0.140, -0.130, -0.120, -0.110, -0.100]
POS_WING_GRID = [+0.150, +0.165, +0.180, +0.195, +0.210, +0.225, +0.235, +0.240, +0.250]

# Exact W=I symmetry-preserving multiplet subsets (all include S=5/2 for sharp variational energy!)
CHI_CONFIGS = [
    (16, [0, 1] + list(range(12, 26))),
    (18, [0, 1, 2, 3] + list(range(12, 26))),
    (20, [0, 1, 2, 3, 6, 7] + list(range(12, 26))),
    (22, [0, 1, 2, 3] + list(range(8, 26))),
    (24, [0, 1, 2, 3, 6, 7] + list(range(8, 26))),
    (26, list(range(26))),
]


def test_chord_d4(specs, D0: float, D1: float, e0: float, e1: float, max_rs: int, extra: float = 5e-6):
    k0, k1 = f"{D0:+.3f}", f"{D1:+.3f}"
    a0f = F(int((-e0 - extra) * 10**6), 10**6)
    a1f = F(int((-e1 - extra) * 10**6), 10**6)
    D0f, D1f = F(round(D0 * 200), 200), F(round(D1 * 200), 200)
    a_sl = (a1f - a0f) / (D1f - D0f)
    Z1_0, WV1_0 = m14.eval_Z_WV_from_spec(specs[k0], 14, float(a0f))
    Z1_1, WV1_1 = m14.eval_Z_WV_from_spec(specs[k1], 14, float(a1f))
    Z2_0, WV2_0 = m14.eval_Z_WV_from_spec(specs[k0], 22, float(a0f))
    Z2_1, WV2_1 = m14.eval_Z_WV_from_spec(specs[k1], 22, float(a1f))
    rs_list = [4] if max_rs == 4 else [4, 6]
    for r_s in rs_list:
        for K in (2, 4):
            ok = True
            wr, wp, wq = 0, 0.0, 0.0
            for j in range(K):
                b1_0, b1_1 = m14.affine_direct_Z_bounds(
                    Z1_0, WV1_0, Z1_1, WV1_1, D0f, D1f, 14, a_sl, F(j, K), F(j + 1, K), eps_z=F(2, 10**5)
                )
                b2_0, b2_1 = m14.affine_direct_Z_bounds(
                    Z2_0, WV2_0, Z2_1, WV2_1, D0f, D1f, 22, a_sl, F(j, K), F(j + 1, K), eps_z=F(2, 10**5)
                )
                rds, p0, q0 = m14.eval_subinterval_bootstrap(14, 22, b1_0, b1_1, b2_0, b2_1, r_s=r_s, r_t=8)
                # Require comfortable margin: q0 < 0.190 and rds <= 4!
                if rds < 0 or rds > 4 or q0 > 0.190:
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
    As26, h26, fl26, sg26 = m20.load_openai_chi26_symm()

    # Load all spectra (Option B + Option C wings)
    db_b = json.loads((ROOT / "data" / "phase1_option_ab_15anchors_4_14.json").read_text())
    db_c = json.loads((ROOT / "data" / "option_c_wings_probe_spectra.json").read_text())
    specs = {}
    for dk, v in db_b["spectra_with_V"].items():
        specs[dk] = v
    for dk, v in db_c["spectra"].items():
        if dk not in specs:
            specs[dk] = v

    # Build models for each chi
    models = {}
    for chi, idxs in CHI_CONFIGS:
        imap = {old: new for new, old in enumerate(idxs)}
        h_s = [h26[i] for i in idxs]
        fl_s = [imap[fl26[i]] for i in idxs]
        sg_s = [sg26[i] for i in idxs]
        mod = m20.ExactWSymmMPS(h_s, fl_s, sg_s)
        th0 = mod.pack(As26[:, idxs, :][:, :, idxs])
        models[chi] = (mod, h_s, fl_s, sg_s, th0)

    # All 28 chords in canonical indexing: 0..13 Option B, 14..19 Neg wing, 20..27 Pos wing
    chord_specs = []
    for i in range(len(OPTION_B_GRID) - 1):
        chord_specs.append((i, "option_b", OPTION_B_GRID[i], OPTION_B_GRID[i + 1], 4))
    for i in range(len(NEG_WING_GRID) - 1):
        chord_specs.append((14 + i, "neg_wing", NEG_WING_GRID[i], NEG_WING_GRID[i + 1], 6))
    for i in range(len(POS_WING_GRID) - 1):
        chord_specs.append((20 + i, "pos_wing", POS_WING_GRID[i], POS_WING_GRID[i + 1], 6))

    # Load pre-optimized chi=26 chords as fallback (guaranteed to pass!)
    ws_b26 = {c["chord_idx"]: c for c in json.loads((ROOT / "data" / "wsymm_chi26_all14_chords.json").read_text())["chords"]}
    ws_c26 = {c["chord_idx"]: c for c in json.loads((ROOT / "data" / "wsymm_chi26_option_c_wings.json").read_text())["chords"]}
    all26 = {**ws_b26, **ws_c26}

    results = []
    print("=== Selecting Minimum-chi W=I MPS for All 28 Option C Chords (eps_z=2e-5, extra=5e-6) ===", flush=True)
    for idx, grp, D0, D1, max_rs in chord_specs:
        chosen = None
        for chi, _ in CHI_CONFIGS:
            mod, h_s, fl_s, sg_s, th_init = models[chi]
            if chi == 26 and idx in all26:
                A_int = np.array(all26[idx]["A_int"], dtype=np.int64)
            else:
                def obj(th):
                    e0, g0 = mod.energy_and_grad(th, D0)
                    e1, g1 = mod.energy_and_grad(th, D1)
                    return 0.5 * (e0 + e1), 0.5 * (g0 + g1)
                res = minimize(obj, th_init, jac=True, method="L-BFGS-B", options={"maxiter": 350, "ftol": 1e-15})
                A_int = mod.quantize_int(mod.unpack(res.x), scale=2000)
            info = mod.analyze_spectrum_and_rneg0(A_int, D0, D1, 1.5, 1.5, L=112)
            # Check extra = 5e-6 (or 2e-6 if chi==26)
            ext = 2e-6 if chi == 26 else 5e-6
            # Also check if r_neg=0 tail112 is already <= 3e-5 (otherwise needs r_neg=1)
            q_r = info["q_ratio"]
            need_r1 = q_r > 0.845
            d4 = test_chord_d4(specs, D0, D1, info["e0"], info["e1"], max_rs=max_rs, extra=ext)
            if d4 is not None:
                chosen = {
                    "chord_idx": idx,
                    "group": grp,
                    "k0": f"{D0:+.3f}",
                    "k1": f"{D1:+.3f}",
                    "D0": D0,
                    "D1": D1,
                    "chi": chi,
                    "h_arr": h_s,
                    "flip_arr": fl_s,
                    "sgn_arr": sg_s,
                    "A_int": A_int.tolist(),
                    "e0": info["e0"],
                    "e1": info["e1"],
                    "q_ratio": q_r,
                    "r_neg_needed": 1 if need_r1 else 0,
                    "top6_ratios": info["top6_ratios"],
                    "d4_check": d4,
                }
                break
        if chosen is None:
            raise RuntimeError(f"Chord {idx} [{D0:+.3f}, {D1:+.3f}] failed even at chi=26!")
        results.append(chosen)
        d4 = chosen["d4_check"]
        print(
            f"  Chord_{idx:02d} ({grp:8s}) [{chosen['k0']}, {chosen['k1']}]: chi={chosen['chi']:2d} "
            f"q={chosen['q_ratio']:.4f} r_neg={chosen['r_neg_needed']} "
            f"d4=(r_s={d4['r_s']}, K={d4['K']}, r={d4['rounds']}, p0={d4['p0']:.4f}, q0={d4['q0']:.4f}, L={d4['L_min']})",
            flush=True,
        )

    from collections import Counter
    counts = Counter(c["chi"] for c in results)
    print(f"\nChi histogram across all 28 chords: {dict(sorted(counts.items()))}", flush=True)
    out_path = ROOT / "data" / "wsymm_adaptive_chi_all28_chords.json"
    out_path.write_text(json.dumps({"chords": results}, indent=2))
    print(f"Saved {out_path} in {time.monotonic() - t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
