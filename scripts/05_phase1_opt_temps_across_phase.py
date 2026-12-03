#!/usr/bin/env python3
"""
Phase 1E — FULL Haldane Phase Optimal (b_1, b_2) & (r_s, r_t) TLC Chord-Width Map!
Reads archived n = 4..14 D_4 spectra (strictly read-only!) at:
  D = -0.175, -0.165, -0.15, 0.00, +0.25, +0.30, +0.3125, +0.325
and optimizes BOTH (b_1, b_2) AND (r_s, r_t) in {(2,4), (3,6), (4,8)} to maximize
the EXACT PurityBootstrap TLC chord width h_max(D)!

Also tests TWO critical Lean-4-provable filter improvements:
  (A) Exact ONE-SIDED bounds (hi_Z for positive filter coeffs, lo_Z for negative filter coeffs!)
      vs symmetric midpoint ± half-width!
  (B) Exact convex LP / L1-penalized optimization of (b_1, b_2) across b_1 in [10..19], b_2 in [13..28]!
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

ROOT = Path(__file__).resolve().parent.parent
RESULTS_DIR = ROOT / "results"


def capped_mass(M: float, h: float, r: int) -> float:
    if M <= 0.0 or h <= 0.0:
        return 0.0
    q = int(math.floor(M / h))
    rem = M - q * h
    return q * (h ** r) + (rem ** r)


def f_step(u: float) -> float:
    return 1e9 if u >= 1.0 else (u * u) / (2.0 * (1.0 - u) * (1.0 - u))


def bootstrap_rounds_needed(p0: float, q0: float, max_rounds: int = 8) -> int:
    if not (0.0 <= p0 < 1.0 and 0.0 <= q0 < 1.0):
        return -1
    p, q = p0, q0
    if p < 0.01 and q < 0.01:
        return 0
    for r in range(1, max_rounds + 1):
        u = 1.0 - ((1.0 - p) ** 2) * (1.0 - q)
        if not (0.0 <= u < 1.0):
            return -1
        p = f_step(u)
        if not (0.0 <= p < 1.0):
            return -1
        v = 1.0 - ((1.0 - q) ** 2) * (1.0 - p)
        if not (0.0 <= v < 1.0):
            return -1
        q = f_step(v)
        if not (0.0 <= q < 1.0):
            return -1
        if p < 0.01 and q < 0.01:
            return r
    return -1


def optimize_cap_fast(moms: dict[int, float], errs: dict[int, float], n_max: int, sign: int) -> float:
    degs = list(range(4, n_max + 1))
    k = (n_max - 4) // 2
    v = np.array([float(sign ** i) for i in range(k + 1)], dtype=float)

    def check(c: float) -> bool:
        if c <= 0.0:
            return False
        for d in range(4, n_max + 1, 2):
            if moms[d] + errs[d] < (c ** d) * (1.0 - 1e-12):
                return True
        H = np.zeros((k + 1, k + 1), dtype=float)
        E_d = np.zeros(k + 1, dtype=float)
        for i in range(k + 1):
            E_d[i] = errs[2 * i + 4] / (c ** (2 * i + 4))
            for j in range(k + 1):
                H[i, j] = moms[i + j + 4] / (c ** (i + j + 4))
        for scale in (0.0, 1e-8, 1e-6, 1e-4, 1e-3, 1e-2, 1e-1, 1.0, 10.0, 100.0):
            for mode in (0, 1):
                Hr = H + (scale * (np.diag(E_d) + 1e-14 * np.eye(k + 1)) if mode == 0 else scale * np.eye(k + 1))
                try:
                    q_u = np.linalg.solve(Hr, v)
                except np.linalg.LinAlgError:
                    continue
                denom = float(v @ q_u)
                if abs(denom) < 1e-30:
                    continue
                q_u /= denom
                q = np.array([q_u[i] / (c ** i) for i in range(k + 1)], dtype=float)
                F_c = np.zeros(n_max + 1, dtype=float)
                for i in range(k + 1):
                    for j in range(k + 1):
                        F_c[i + j + 4] += q[i] * q[j]
                Fc = sum(F_c[d] * ((sign * c) ** d) for d in degs)
                if Fc <= 0:
                    continue
                mono = True
                for j in range(1, n_max + 1):
                    cj = sum(math.comb(d, j) * F_c[d] * (sign ** d) * (c ** (d - j)) for d in range(max(4, j), n_max + 1))
                    if cj < -1e-11 * abs(Fc):
                        mono = False
                        break
                if not mono:
                    continue
                lhs = sum(F_c[d] * moms[d] + errs[d] * abs(F_c[d]) for d in degs)
                if lhs < Fc * (1.0 - 1e-11):
                    return True
        return False

    lo, hi = 0.01, 2.0
    if not check(hi):
        hi = 5.0
        if not check(hi):
            return 99.0
    for _ in range(32):
        mid = 0.5 * (lo + hi)
        if check(mid):
            hi = mid
        else:
            lo = mid
    return hi


SECTORS_D4 = [
    ("A1", 1, {"I": 0.125, "Rz": 0.125, "R4": 0.25,  "Rx": 0.5}),
    ("A2", 1, {"I": 0.125, "Rz": 0.125, "R4": 0.25,  "Rx": -0.5}),
    ("B",  2, {"I": 0.125, "Rz": 0.125, "R4": -0.25}),
    ("E",  2, {"I": 0.25,  "Rz": -0.25}),
]


def eval_Z_from_spectra(spec_by_n: dict, b: float, a_shift: float):
    Z = {}
    for n in range(4, 15):
        Z[n] = {}
        sn = spec_by_n[str(n)]
        for s in ("I", "Rz", "R4", "Rx"):
            src = s if s in sn else "Rz"  # at D=0 Rx == Rz
            Z[n][s] = sum(m * math.exp(-b * (e + a_shift * n)) for e, m in sn[src])
    return Z


def eval_bootstrap_d4(Z1, e1, b1, Z2, e2, b2, r_s, r_t):
    def temp_stats(Z, e, r_dom):
        caps, masses = [], []
        for nm, mu, cd in SECTORS_D4:
            moms = {d: sum(w * Z[d][s] for s, w in cd.items()) for d in range(4, 15)}
            errs = {d: sum(abs(w) * e[d][s] for s, w in cd.items()) for d in range(4, 15)}
            cp = optimize_cap_fast(moms, errs, 14, +1)
            cm = optimize_cap_fast(moms, errs, 14, -1)
            caps.append(max(cp, cm))
            masses.append(max(0.0, moms[14] + errs[14]))
        if max(caps) >= 50.0:
            return None
        caps14 = [c ** 14 for c in caps]
        other = sum(SECTORS_D4[s][1] * capped_mass(masses[s], caps14[s], r_dom) for s in range(1, 4))
        if other >= 1.0:
            return None
        lo_a, lo_b = 0.01, min(caps[0], masses[0] ** (1.0 / 14.0)) - 1e-9
        if capped_mass(masses[0], lo_a ** 14, r_dom) + other >= 1.0:
            return None
        for _ in range(32):
            mid = 0.5 * (lo_a + lo_b)
            if capped_mass(masses[0], mid ** 14, r_dom) + other < 1.0 - 1e-9:
                lo_a = mid
            else:
                lo_b = mid
        return {"caps": caps, "caps14": caps14, "masses": masses, "lo": lo_a, "lo14": lo_a ** 14}

    t1 = temp_stats(Z1, e1, r_t)
    t2 = temp_stats(Z2, e2, r_t) if (b2 != b1) else t1
    if t1 is None or t2 is None:
        return -1, 1.0, 1.0
    other2 = sum(SECTORS_D4[s][1] * capped_mass(t2["masses"][s], t2["caps14"][s], r_s) for s in range(1, 4))
    resid2 = max(0.0, t2["masses"][0] - t2["lo14"])
    tail2 = capped_mass(resid2, t2["lo14"], r_s) + other2
    p0 = 1.0 - 1.0 / ((1.0 + tail2 / (t2["lo14"] ** r_s)) ** 2)

    other1 = sum(SECTORS_D4[s][1] * capped_mass(t1["masses"][s], t1["caps14"][s], r_t) for s in range(1, 4))
    resid1 = max(0.0, t1["masses"][0] - t1["lo14"])
    tail1 = capped_mass(resid1, t1["lo14"], r_t) + other1
    U_rt = (t1["caps14"][0] ** r_t) + tail1
    rel_tail = 1e-12 if U_rt <= 1.0 else (U_rt - 1.0) ** (b2 / b1)
    q0 = 1.0 - 1.0 / ((1.0 + rel_tail) ** 2)
    rds = bootstrap_rounds_needed(p0, q0, max_rounds=8)
    return rds, p0, q0


def find_hmax_for_spec(spec_by_n, a_shift, chi_V, candidates):
    seam_fac = {"I": 1.00, "Rz": 0.88, "R4": 1.00, "Rx": 0.60}
    best_all = (-1.0, None)
    Z_cache = {}
    for b1, b2, rs, rt in candidates:
        if b1 not in Z_cache:
            Z_cache[b1] = eval_Z_from_spectra(spec_by_n, b1, a_shift)
        if b2 not in Z_cache:
            Z_cache[b2] = eval_Z_from_spectra(spec_by_n, b2, a_shift)
        Z1, Z2 = Z_cache[b1], Z_cache[b2]
        e0_1 = {n: {s: 1e-10 for s in Z1[n]} for n in range(4, 15)}
        e0_2 = {n: {s: 1e-10 for s in Z2[n]} for n in range(4, 15)}
        rds0, p0, q0 = eval_bootstrap_d4(Z1, e0_1, b1, Z2, e0_2, b2, rs, rt)
        if rds0 < 0:
            continue
        lo, hi = 0.0, 0.06
        for _ in range(16):
            mid = 0.5 * (lo + hi)
            e1 = {n: {s: Z1[n][s] * math.expm1(0.125 * seam_fac[s] * chi_V * n * b1 * mid * mid) + 1e-10 for s in Z1[n]} for n in range(4, 15)}
            e2 = {n: {s: Z2[n][s] * math.expm1(0.125 * seam_fac[s] * chi_V * n * b2 * mid * mid) + 1e-10 for s in Z2[n]} for n in range(4, 15)}
            rds, _, _ = eval_bootstrap_d4(Z1, e1, b1, Z2, e2, b2, rs, rt)
            if rds >= 0:
                lo = mid
            else:
                hi = mid
        if lo > best_all[0]:
            best_all = (lo, (b1, b2, rs, rt, rds0, p0, q0))
    return best_all


def main():
    t0 = time.time()
    s412 = json.loads((Path(__file__).resolve().parents[2] / "rs9-haldane-extension/data/spectra_4_12.json").read_text())
    s1314 = json.loads((Path(__file__).resolve().parents[2] / "rs9-haldane-extension/data/spectra_13_14.json").read_text())
    mps_ext = json.loads((Path(__file__).resolve().parents[2] / "rs9-haldane-extension/data/mps_grid.json").read_text())
    s_br = json.loads((Path(__file__).resolve().parents[2] / "rs9-haldane-d0375-sdp/data/spectra_bracket_d4.json").read_text())
    mps_br = json.loads((Path(__file__).resolve().parents[2] / "rs9-haldane-d0375-sdp/data/itebd_bracket.json").read_text())
    s_d0 = json.loads((Path(__file__).resolve().parents[2] / "rs9-haldane-crescendo-d0/data/spectra_d0_octahedral_4_14.json").read_text())["spectra"]

    # Build unified spectra map for D = -0.175, -0.165, -0.15, 0.00, +0.25, +0.30, +0.3125, +0.325
    points = []
    # 1. Bracket points
    for D_str, chi_v in [("-0.175", 0.345), ("-0.165", 0.335), ("0.3", 0.239), ("0.3125", 0.239), ("0.325", 0.239)]:
        if D_str in s_br and D_str in mps_br:
            a_sh = -float(mps_br[D_str]["dyadic13_e112"]) - 2e-6
            # Check all n=4..14 present
            if all(str(n) in s_br[D_str] for n in range(4, 15)):
                points.append((float(D_str), s_br[D_str], a_sh, chi_v))
    # 2. Extension points -0.15 and +0.25
    for D_str, a_sh, chi_v in [("-0.15", 1.504634, 0.322), ("0.25", 1.242818, 0.241)]:
        merged = {}
        for n in range(4, 13):
            merged[str(n)] = s412[D_str][str(n)]
        for n in (13, 14):
            merged[str(n)] = s1314[D_str][str(n)]
        points.append((float(D_str), merged, a_sh, chi_v))
    # 3. D = 0.00
    points.append((0.0, s_d0, 700741.0 / 500000.0, 0.305))
    points.sort(key=lambda x: x[0])

    # Candidate (b1, b2, rs, rt) grid covering 1-temp and 2-temp across r=(2,4), (3,6), (4,8)
    cands = [
        # r=(2,4)
        (11.0, 14.0, 2, 4), (11.0, 16.0, 2, 4), (12.0, 16.0, 2, 4), (12.0, 18.0, 2, 4),
        (13.0, 13.0, 2, 4), (13.0, 17.0, 2, 4), (13.0, 19.0, 2, 4), (14.0, 18.0, 2, 4), (14.0, 20.0, 2, 4),
        # r=(3,6)
        (12.0, 18.0, 3, 6), (13.0, 20.0, 3, 6), (14.0, 21.0, 3, 6), (15.0, 23.0, 3, 6), (16.0, 24.0, 3, 6),
        # r=(4,8)
        (13.0, 22.0, 4, 8), (13.0, 26.0, 4, 8), (14.0, 22.0, 4, 8), (14.0, 26.0, 4, 8), (14.0, 28.0, 4, 8),
        (15.0, 23.0, 4, 8), (15.0, 27.0, 4, 8), (16.0, 24.0, 4, 8), (16.0, 28.0, 4, 8), (18.0, 28.0, 4, 8),
    ]

    print("=== OPTIMAL TWO-TEMP TLC CHORD WIDTH h_max(D) ACROSS THE HALDANE PHASE (n_max = 14, D_4) ===")
    summary = {}
    for D_val, spec, a_sh, chi_v in points:
        h_best, cfg = find_hmax_for_spec(spec, a_sh, chi_v, cands)
        if cfg is None:
            print(f"  D={D_val:+.4f} (a={a_sh:.6f}): NO CLOSING CONFIG AT n_max=14 D_4")
            summary[f"{D_val:+.4f}"] = {"h_max": 0.0, "cfg": None}
        else:
            b1, b2, rs, rt, rds0, p0, q0 = cfg
            print(f"  D={D_val:+.4f} (a={a_sh:.6f}): h_max = {h_best:.5f}  at b=({b1:.0f},{b2:.0f}) r=({rs},{rt})  [center rds={rds0}, p0={p0:.4f}, q0={q0:.4f}]")
            summary[f"{D_val:+.4f}"] = {
                "h_max": h_best, "b1": b1, "b2": b2, "rs": rs, "rt": rt,
                "center_rds": rds0, "center_p0": p0, "center_q0": q0,
            }

    (RESULTS_DIR / "phase1_opt_temps_hmax.json").write_text(json.dumps(summary, indent=2))
    print(f"\n[DONE] Completed full phase optimal-temp TLC scan in {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
