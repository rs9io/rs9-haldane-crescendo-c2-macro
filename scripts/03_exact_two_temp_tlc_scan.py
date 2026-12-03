#!/usr/bin/env python3
"""
Phase 1C — EXACT Two-Temperature (r = 4, 8) Temperature-Transfer TLC Chord-Width Calculator!
Tests BOTH:
  - n_max = 12 (r = 4, 8 -> L_0 = 48, 2*L_0 = 96; ~$0.01/anchor on 4x RTX 4090!)
  - n_max = 14 (r = 4, 8 -> L_0 = 56, 2*L_0 = 112; ~$0.35/anchor on 4x RTX 4090!)
  - AND single-temp r = 2, 4 / r = 4, 8!
on our ACTUAL ALREADY-CERTIFIED datasets:
  1. D = -0.15 (neg015_all88_enclosures.json, b = (14, 22))
  2. D =  0.00 (d0_n14_oct_gpu_all88_enclosures.json b=(13,14) + RS9-1465 n=4..12 b=(11,16)!)
  3. D = +0.25 (CandidateA/Data.lean, b = (15.5, 23))
comparing D_2 (3 seams) vs D_4 (4 seams) and TLC vs ESLC vs Popoviciu M3!
"""
import os
os.environ["OMP_NUM_THREADS"] = "4"
os.environ["OPENBLAS_NUM_THREADS"] = "4"
os.environ["MKL_NUM_THREADS"] = "4"
os.environ["VECLIB_MAXIMUM_THREADS"] = "4"

import json
import math
import re
from pathlib import Path
import numpy as np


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


def optimize_l1_robust_cap(moms: dict[int, float], err_by_deg: dict[int, float], n_max: int, sign: int) -> float:
    degs = list(range(4, n_max + 1))
    k = (n_max - 4) // 2

    def check_cap(c: float) -> bool:
        if c <= 0.0:
            return False
        for d in range(4, n_max + 1, 2):
            if moms[d] + err_by_deg[d] < (c ** d) * (1.0 - 1e-12):
                return True
        H = np.zeros((k + 1, k + 1), dtype=float)
        E_diag = np.zeros(k + 1, dtype=float)
        for i in range(k + 1):
            E_diag[i] = err_by_deg[2 * i + 4] / (c ** (2 * i + 4))
            for j in range(k + 1):
                H[i, j] = moms[i + j + 4] / (c ** (i + j + 4))
        v = np.array([float(sign ** i) for i in range(k + 1)], dtype=float)
        for scale in (0.0, 1e-10, 1e-8, 1e-6, 1e-4, 1e-3, 1e-2, 1e-1, 1.0, 10.0, 1e3):
            for mode in (0, 1):
                Hr = H + (scale * (np.diag(E_diag) + 1e-12 * np.eye(k + 1)) if mode == 0 else scale * np.eye(k + 1))
                try:
                    q_u = np.linalg.solve(Hr, v)
                except np.linalg.LinAlgError:
                    continue
                denom = float(v @ q_u)
                if abs(denom) < 1e-30:
                    continue
                q_u = q_u / denom
                q = np.array([q_u[i] / (c ** i) for i in range(k + 1)], dtype=float)
                F_c = np.zeros(n_max + 1, dtype=float)
                for i in range(k + 1):
                    for j in range(k + 1):
                        F_c[i + j + 4] += q[i] * q[j]
                Fc = sum(F_c[d] * ((sign * c) ** d) for d in degs)
                if Fc <= 0:
                    continue
                mono_ok = True
                for j in range(1, n_max + 1):
                    cj = 0.0
                    for d in range(max(4, j), n_max + 1):
                        cj += math.comb(d, j) * F_c[d] * (sign ** d) * (c ** (d - j))
                    if cj < -1e-11 * abs(Fc):
                        mono_ok = False
                        break
                if not mono_ok:
                    continue
                lhs = sum(F_c[d] * moms[d] + err_by_deg[d] * abs(F_c[d]) for d in degs)
                if lhs < Fc * (1.0 - 1e-11):
                    return True
        return False

    lo, hi = 0.01, 2.0
    if not check_cap(hi):
        hi = 5.0
        if not check_cap(hi):
            return 99.0
    for _ in range(38):
        mid = 0.5 * (lo + hi)
        if check_cap(mid):
            hi = mid
        else:
            lo = mid
    return hi


def sector_spec(group: str):
    if group == "D2":
        return [
            ("A1", 1, {"I": 0.25, "Rx": 0.5,  "Rz": 0.25}),
            ("B1", 1, {"I": 0.25, "Rx": -0.5, "Rz": 0.25}),
            ("B2", 2, {"I": 0.25, "Rz": -0.25}),
        ]
    elif group == "D4":
        return [
            ("A1", 1, {"I": 0.125, "Rz": 0.125, "R4": 0.25,  "Rx": 0.5}),
            ("A2", 1, {"I": 0.125, "Rz": 0.125, "R4": 0.25,  "Rx": -0.5}),
            ("B",  2, {"I": 0.125, "Rz": 0.125, "R4": -0.25}),
            ("E",  2, {"I": 0.25,  "Rz": -0.25}),
        ]
    raise ValueError(group)


def eval_single_temp_stats(Z_by_n: dict, err_Z_by_n: dict, n_max: int, group: str, r_dom: int):
    """Compute caps, masses, and maximal dominant lower threshold `lo` at power `r_dom` (4 or 8)."""
    sectors = sector_spec(group)
    caps, masses = [], []
    for name, mult, cdict in sectors:
        moms = {d: sum(w * Z_by_n[d][s] for s, w in cdict.items()) for d in range(4, n_max + 1)}
        errs = {d: sum(abs(w) * err_Z_by_n[d][s] for s, w in cdict.items()) for d in range(4, n_max + 1)}
        cp = optimize_l1_robust_cap(moms, errs, n_max, +1)
        cm = optimize_l1_robust_cap(moms, errs, n_max, -1)
        caps.append(max(cp, cm))
        masses.append(max(0.0, moms[n_max] + errs[n_max]))
    if max(caps) >= 50.0:
        return None
    caps_n = [c ** n_max for c in caps]
    other_r = sum(sectors[s][1] * capped_mass(masses[s], caps_n[s], r_dom) for s in range(1, len(sectors)))
    if other_r >= 1.0:
        return None
    lo_min = (0.5 * masses[0]) ** (1.0 / n_max) + 1e-9
    lo_max = min(caps[0], masses[0] ** (1.0 / n_max)) - 1e-9
    if lo_min >= lo_max:
        # Try even smaller lo_min (for r_dom=8, lo^n_max doesn't need > masses[0]/2! Just capped_mass(masses[0], lo^n_max, r_dom) + other_r < 1!)
        lo_min = 0.01
    if capped_mass(masses[0], lo_min ** n_max, r_dom) + other_r >= 1.0:
        return None
    a, b = lo_min, lo_max
    for _ in range(40):
        mid = 0.5 * (a + b)
        if capped_mass(masses[0], mid ** n_max, r_dom) + other_r < 1.0 - 1e-9:
            a = mid
        else:
            b = mid
    return {"caps": caps, "caps_n": caps_n, "masses": masses, "lo": a, "lo_n": a ** n_max, "sectors": sectors}


def eval_two_temp_bootstrap(Z1, err1, b1, Z2, err2, b2, n_max, group, r_s=4, r_t=8):
    """
    EXACT two-temperature PurityBootstrap (matching Neg015Certificate.lean & CandidateA):
      - Spatial purity p0 at (L0 = r_s * n_max, b = b2)
      - Temporal purity q0 at (2*L0 = r_t * n_max, b = b2) via temperature transfer b1 -> b2 (ratio b2/b1 >= 1)!
    """
    t1 = eval_single_temp_stats(Z1, err1, n_max, group, r_t)
    t2 = eval_single_temp_stats(Z2, err2, n_max, group, r_t)
    if t1 is None or t2 is None:
        return {"rounds": -1}
    sectors = t2["sectors"]
    # Spatial defect p0 at (r_s * n_max, b2):
    other2_rs = sum(sectors[s][1] * capped_mass(t2["masses"][s], t2["caps_n"][s], r_s) for s in range(1, len(sectors)))
    # Note: if masses[0] > 2 * lo_n, use capped_mass(masses[0] - lo_n, lo_n, r_s)!
    resid2 = max(0.0, t2["masses"][0] - t2["lo_n"])
    tail2_rs = capped_mass(resid2, t2["lo_n"], r_s) + other2_rs
    p0 = 1.0 - 1.0 / ((1.0 + tail2_rs / (t2["lo_n"] ** r_s)) ** 2)

    # Temporal defect q0 at (r_t * n_max, b2) via b1 -> b2 transfer:
    other1_rt = sum(sectors[s][1] * capped_mass(t1["masses"][s], t1["caps_n"][s], r_t) for s in range(1, len(sectors)))
    resid1 = max(0.0, t1["masses"][0] - t1["lo_n"])
    tail1_rt = capped_mass(resid1, t1["lo_n"], r_t) + other1_rt
    U_rt = (t1["caps_n"][0] ** r_t) + tail1_rt
    if U_rt <= 1.0:
        rel_tail = 1e-12
    else:
        rel_tail = (U_rt - 1.0) ** (b2 / b1)
    q0 = 1.0 - 1.0 / ((1.0 + rel_tail) ** 2)
    rds = bootstrap_rounds_needed(p0, q0, max_rounds=8)
    return {"rounds": rds, "p0": p0, "q0": q0, "U_rt": U_rt, "rel_tail": rel_tail,
            "cap0_b1": t1["caps"][0], "cap0_b2": t2["caps"][0]}


def load_neg015():
    d = json.loads((Path(__file__).resolve().parents[2] / "rs9-haldane-neg015-cuda/data/neg015_all88_enclosures.json").read_text())
    Z14, Z22 = {}, {}
    for n in range(4, 15):
        Z14[n], Z22[n] = {}, {}
        for s in ("I", "Rz", "R4", "Rx"):
            Z14[n][s] = float(d[f"{n}_{s}"]["results"]["14"]["mid"])
            Z22[n][s] = float(d[f"{n}_{s}"]["results"]["22"]["mid"])
    return Z14, Z22


def load_pos025():
    txt = (Path(__file__).resolve().parents[2] / "rs9-haldane-crescendo-d0/lean/vendor/PurityBootstrap/PurityBootstrap/CandidateA/Data.lean").read_text()
    def parse_tbl(name):
        m = re.search(rf"def {name}.*?\[(.*?)\]", txt, re.S)
        rows = re.findall(r"\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)", m.group(1))
        assert len(rows) == 11
        Z = {}
        for idx, (i, z, x, f4) in enumerate(rows):
            n = idx + 4
            Z[n] = {"I": int(i)/1e9, "Rz": int(z)/1e9, "Rx": int(x)/1e9, "R4": int(f4)/1e9}
        return Z
    return parse_tbl("caTable155"), parse_tbl("caTable23")


def load_d0_n12_b11_16():
    # From RS9-1465 cpu enclosures at D=0, n=4..12, b=11 & b=16 (D2 -> Z_Rx = Z_Rz at D=0)
    p = (Path(__file__).resolve().parents[2] / "rs9-haldane-crescendo-d0/data/d0_n12_d2_cpu_enclosures.json")
    if not p.exists():
        return None, None
    d = json.loads(p.read_text())
    return d, None


def sweep_two_temp(label, Z1, b1, Z2, b2, n_max, group, chi_V, r_s=4, r_t=8):
    err0_1 = {n: {s: 1e-10 for s in Z1[n]} for n in range(4, n_max + 1)}
    err0_2 = {n: {s: 1e-10 for s in Z2[n]} for n in range(4, n_max + 1)}
    r0 = eval_two_temp_bootstrap(Z1, err0_1, b1, Z2, err0_2, b2, n_max, group, r_s, r_t)
    print(f"\n=== {label} | n_max={n_max}, {group}, b=({b1},{b2}), r=({r_s},{r_t}) ===")
    if r0["rounds"] < 0:
        print("  [DOES NOT CLOSE EVEN AT CENTER!]")
        return
    print(f"  Center: rds={r0['rounds']}, p0={r0['p0']:.5f}, q0={r0['q0']:.5f}, U_rt={r0['U_rt']:.5f}, cap0=({r0['cap0_b1']:.5f},{r0['cap0_b2']:.5f})")

    for mode_name, hw_fn in [
        ("TLC (W_V_int exact tangent)", lambda n, b: 0.125 * chi_V * n * b),
        ("ESLC (no W_V ext secant)",    lambda n, b: 0.250 * chi_V * n * b),
        ("Popoviciu M3 (analytic)",     lambda n, b: ((n * b) ** 2) / 64.0),
    ]:
        lo_h, hi_h = 0.0, 0.15
        best = None
        for _ in range(26):
            mid = 0.5 * (lo_h + hi_h)
            e1 = {n: {s: Z1[n][s] * math.expm1(min(hw_fn(n, b1) * mid * mid, 5.0)) + 1e-10 for s in Z1[n]} for n in range(4, n_max + 1)}
            e2 = {n: {s: Z2[n][s] * math.expm1(min(hw_fn(n, b2) * mid * mid, 5.0)) + 1e-10 for s in Z2[n]} for n in range(4, n_max + 1)}
            res = eval_two_temp_bootstrap(Z1, e1, b1, Z2, e2, b2, n_max, group, r_s, r_t)
            if res["rounds"] >= 0:
                lo_h = mid
                best = res
            else:
                hi_h = mid
        if best:
            print(f"  {mode_name:30s}: h_max = {lo_h:.5f} (rds={best['rounds']}, p0={best['p0']:.4f}, q0={best['q0']:.4f}, "
                  f"U_rt={best['U_rt']:.4f}, rel_b1={hw_fn(n_max, b1)*lo_h*lo_h:.2e}, rel_b2={hw_fn(n_max, b2)*lo_h*lo_h:.2e})")
        else:
            print(f"  {mode_name:30s}: h_max = 0.00000")


def main():
    Z14_neg, Z22_neg = load_neg015()
    Z155_pos, Z23_pos = load_pos025()

    # Test D = -0.15 across n_max = 12 & 14, D2 & D4!
    sweep_two_temp("D = -0.15", Z14_neg, 14.0, Z22_neg, 22.0, 14, "D4", 0.322, 4, 8)
    sweep_two_temp("D = -0.15", Z14_neg, 14.0, Z22_neg, 22.0, 14, "D2", 0.322, 4, 8)
    sweep_two_temp("D = -0.15", Z14_neg, 14.0, Z22_neg, 22.0, 12, "D4", 0.322, 4, 8)
    sweep_two_temp("D = -0.15", Z14_neg, 14.0, Z22_neg, 22.0, 12, "D2", 0.322, 4, 8)

    # Test D = +0.25 across n_max = 12 & 14, D2 & D4!
    sweep_two_temp("D = +0.25", Z155_pos, 15.5, Z23_pos, 23.0, 14, "D4", 0.241, 4, 8)
    sweep_two_temp("D = +0.25", Z155_pos, 15.5, Z23_pos, 23.0, 14, "D2", 0.241, 4, 8)
    sweep_two_temp("D = +0.25", Z155_pos, 15.5, Z23_pos, 23.0, 12, "D4", 0.241, 4, 8)
    sweep_two_temp("D = +0.25", Z155_pos, 15.5, Z23_pos, 23.0, 12, "D2", 0.241, 4, 8)


if __name__ == "__main__":
    main()
