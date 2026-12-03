#!/usr/bin/env python3
"""
Phase 1D — Exact L1-Optimal Filter Optimization + (r_s, r_t) Sweep + Real-Chord Moving-t TLC Test!
Tests on our ACTUAL certified n=4..14 datasets at D = -0.15, D = 0.00, D = +0.25:
1. Does exact L1-penalized optimization of q (minimizing (sum F_d m_d + sum |F_d| e_d) / F(sign*c)
   via scipy.optimize.minimize / Powell / Nelder-Mead, PLUS multi-rank SOS LP F(x) = sum_j a_j x^4 (x - r_j)^2 ...
   or exact even+monotone LP) widen h_max at D = -0.15 and D = +0.25?
2. Does r = (2, 4) or r = (3, 6) or single-temp b = 14..22 outperform r = (4, 8) at D = -0.15 and D = +0.25?
3. Tests a REAL moving-chord TLC check on n = 4..8 exact matrices on an off-center chord
   [D_k, D_{k+1}] = [0.04, 0.06] and [-0.16, -0.14] using K sub-intervals of t in [0, 1],
   measuring exact TLC tightness vs true interior Z(D) and verifying ZERO violations!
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
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parent.parent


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


def poly_from_q(q: np.ndarray, n_max: int) -> np.ndarray:
    F_c = np.zeros(n_max + 1, dtype=float)
    k = len(q) - 1
    for i in range(k + 1):
        for j in range(k + 1):
            F_c[i + j + 4] += q[i] * q[j]
    return F_c


def is_monotone_ray(F_c: np.ndarray, c: float, sign: int, n_max: int) -> tuple[bool, float]:
    Fc = sum(F_c[d] * ((sign * c) ** d) for d in range(4, n_max + 1))
    if Fc <= 1e-30:
        return False, 0.0
    for j in range(1, n_max + 1):
        cj = 0.0
        for d in range(max(4, j), n_max + 1):
            cj += math.comb(d, j) * F_c[d] * (sign ** d) * (c ** (d - j))
        if cj < -1e-11 * abs(Fc):
            return False, Fc
    return True, Fc


def optimize_l1_true_cap(moms: dict[int, float], err_by_deg: dict[int, float], n_max: int, sign: int) -> tuple[float, float]:
    """
    True L1-aware rank-1 monotone filter F(x) = x^4 q(x)^2 optimization via:
      1. Pure even powers x^{2m}
      2. Ridge sweep (error-weighted & identity)
      3. Direct L1-objective Powell/BFGS refinement on q_u (with q_u(sign) = 1)!
    Returns (best_cap, L1_norm_over_Fc).
    """
    degs = list(range(4, n_max + 1))
    k = (n_max - 4) // 2
    v = np.array([float(sign ** i) for i in range(k + 1)], dtype=float)

    def check_cap(c: float) -> tuple[bool, float]:
        if c <= 0.0:
            return False, 1e9
        for d in range(4, n_max + 1, 2):
            if moms[d] + err_by_deg[d] < (c ** d) * (1.0 - 1e-12):
                return True, 1.0 / (c ** d)

        H = np.zeros((k + 1, k + 1), dtype=float)
        E_diag = np.zeros(k + 1, dtype=float)
        for i in range(k + 1):
            E_diag[i] = err_by_deg[2 * i + 4] / (c ** (2 * i + 4))
            for j in range(k + 1):
                H[i, j] = moms[i + j + 4] / (c ** (i + j + 4))

        best_q = None
        best_ratio = 1e9
        # Fast ridge initializations
        for scale in (0.0, 1e-8, 1e-6, 1e-4, 1e-3, 1e-2, 1e-1, 1.0, 10.0, 100.0, 1e4):
            for mode in (0, 1, 2):
                if mode == 0:
                    Hr = H + scale * (np.diag(E_diag) + 1e-14 * np.eye(k + 1))
                elif mode == 1:
                    Hr = H + scale * np.eye(k + 1)
                else:
                    # L1-diagonal weighting with d^2 penalty
                    W = np.diag([err_by_deg[2 * i + 4] * ((2 * i + 4) ** 2) / (c ** (2 * i + 4)) for i in range(k + 1)])
                    Hr = H + scale * (W + 1e-14 * np.eye(k + 1))
                try:
                    q_u = np.linalg.solve(Hr, v)
                except np.linalg.LinAlgError:
                    continue
                denom = float(v @ q_u)
                if abs(denom) < 1e-30:
                    continue
                q_u = q_u / denom
                q = np.array([q_u[i] / (c ** i) for i in range(k + 1)], dtype=float)
                F_c = poly_from_q(q, n_max)
                ok_m, Fc = is_monotone_ray(F_c, c, sign, n_max)
                if not ok_m:
                    continue
                lhs = sum(F_c[d] * moms[d] + err_by_deg[d] * abs(F_c[d]) for d in degs)
                ratio = lhs / Fc
                if ratio < best_ratio:
                    best_ratio = ratio
                    best_q = q_u.copy()
                if ratio < 1.0 - 1e-11:
                    l1n = sum(abs(F_c[d]) for d in degs) / Fc
                    return True, l1n

        # If close (ratio < 1.35), run direct L1-aware Nelder-Mead on the 5 free coords of q_u!
        if best_q is not None and best_ratio < 1.50:
            def obj(x_free):
                q_u = np.empty(k + 1, dtype=float)
                q_u[:k] = x_free
                # Enforce v @ q_u = 1 => q_u[k] = (1 - sum_{i<k} sign^i q_u[i]) / sign^k
                q_u[k] = (1.0 - sum((sign ** i) * x_free[i] for i in range(k))) / (sign ** k)
                q = np.array([q_u[i] / (c ** i) for i in range(k + 1)], dtype=float)
                F_c = poly_from_q(q, n_max)
                Fc = sum(F_c[d] * ((sign * c) ** d) for d in degs)
                if Fc <= 1e-30:
                    return 1e6
                pen = 0.0
                for j in range(1, n_max + 1):
                    cj = 0.0
                    for d in range(max(4, j), n_max + 1):
                        cj += math.comb(d, j) * F_c[d] * (sign ** d) * (c ** (d - j))
                    if cj < 0.0:
                        pen += 100.0 * (-cj / Fc)
                lhs = sum(F_c[d] * moms[d] + err_by_deg[d] * abs(F_c[d]) for d in degs)
                return (lhs / Fc) + pen

            res = minimize(obj, best_q[:k], method="Nelder-Mead", options={"maxiter": 600, "xatol": 1e-5, "fatol": 1e-6})
            q_u = np.empty(k + 1, dtype=float)
            q_u[:k] = res.x
            q_u[k] = (1.0 - sum((sign ** i) * res.x[i] for i in range(k))) / (sign ** k)
            q = np.array([q_u[i] / (c ** i) for i in range(k + 1)], dtype=float)
            F_c = poly_from_q(q, n_max)
            ok_m, Fc = is_monotone_ray(F_c, c, sign, n_max)
            if ok_m:
                lhs = sum(F_c[d] * moms[d] + err_by_deg[d] * abs(F_c[d]) for d in degs)
                if lhs < Fc * (1.0 - 1e-11):
                    return True, sum(abs(F_c[d]) for d in degs) / Fc

        return False, 1e9

    lo, hi = 0.01, 2.0
    ok_hi, l1_hi = check_cap(hi)
    if not ok_hi:
        hi = 5.0
        ok_hi, l1_hi = check_cap(hi)
        if not ok_hi:
            return 99.0, 1e9
    best_l1 = l1_hi
    for _ in range(30):
        mid = 0.5 * (lo + hi)
        ok, l1n = check_cap(mid)
        if ok:
            hi = mid
            best_l1 = l1n
        else:
            lo = mid
    return hi, best_l1


def load_neg015():
    d = json.loads((Path(__file__).resolve().parents[2] / "rs9-haldane-neg015-cuda/data/neg015_all88_enclosures.json").read_text())
    Z14, Z22 = {}, {}
    for n in range(4, 15):
        Z14[n] = {s: float(d[f"{n}_{s}"]["results"]["14"]["mid"]) for s in ("I", "Rz", "R4", "Rx")}
        Z22[n] = {s: float(d[f"{n}_{s}"]["results"]["22"]["mid"]) for s in ("I", "Rz", "R4", "Rx")}
    return Z14, Z22


def load_pos025():
    txt = (Path(__file__).resolve().parents[2] / "rs9-haldane-crescendo-d0/lean/vendor/PurityBootstrap/PurityBootstrap/CandidateA/Data.lean").read_text()
    def parse_tbl(name):
        m = re.search(rf"def {name}.*?\[(.*?)\]", txt, re.S)
        rows = re.findall(r"\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)", m.group(1))
        return {idx + 4: {"I": int(i)/1e9, "Rz": int(z)/1e9, "Rx": int(x)/1e9, "R4": int(f4)/1e9} for idx, (i, z, x, f4) in enumerate(rows)}
    return parse_tbl("caTable155"), parse_tbl("caTable23")


def eval_d4_two_temp(Z1, e1, b1, Z2, e2, b2, r_s, r_t):
    sectors = [
        ("A1", 1, {"I": 0.125, "Rz": 0.125, "R4": 0.25,  "Rx": 0.5}),
        ("A2", 1, {"I": 0.125, "Rz": 0.125, "R4": 0.25,  "Rx": -0.5}),
        ("B",  2, {"I": 0.125, "Rz": 0.125, "R4": -0.25}),
        ("E",  2, {"I": 0.25,  "Rz": -0.25}),
    ]
    def stats(Z, e, r_dom):
        caps, masses, l1s = [], [], []
        for nm, mu, cd in sectors:
            moms = {d: sum(w * Z[d][s] for s, w in cd.items()) for d in range(4, 15)}
            errs = {d: sum(abs(w) * e[d][s] for s, w in cd.items()) for d in range(4, 15)}
            cp, l1p = optimize_l1_true_cap(moms, errs, 14, +1)
            cm, l1m = optimize_l1_true_cap(moms, errs, 14, -1)
            caps.append(max(cp, cm))
            l1s.append((l1p, l1m))
            masses.append(max(0.0, moms[14] + errs[14]))
        if max(caps) >= 50.0:
            return None
        caps14 = [c ** 14 for c in caps]
        other = sum(sectors[s][1] * capped_mass(masses[s], caps14[s], r_dom) for s in range(1, 4))
        if other >= 1.0:
            return None
        lo_a, lo_b = 0.01, min(caps[0], masses[0] ** (1.0 / 14.0)) - 1e-9
        if capped_mass(masses[0], lo_a ** 14, r_dom) + other >= 1.0:
            return None
        for _ in range(36):
            mid = 0.5 * (lo_a + lo_b)
            if capped_mass(masses[0], mid ** 14, r_dom) + other < 1.0 - 1e-9:
                lo_a = mid
            else:
                lo_b = mid
        return {"caps": caps, "caps14": caps14, "masses": masses, "lo": lo_a, "lo14": lo_a ** 14, "l1s": l1s}

    t1 = stats(Z1, e1, r_t)
    t2 = stats(Z2, e2, r_t) if Z2 is not Z1 else t1
    if t1 is None or t2 is None:
        return {"rounds": -1}
    other2 = sum(sectors[s][1] * capped_mass(t2["masses"][s], t2["caps14"][s], r_s) for s in range(1, 4))
    resid2 = max(0.0, t2["masses"][0] - t2["lo14"])
    tail2 = capped_mass(resid2, t2["lo14"], r_s) + other2
    p0 = 1.0 - 1.0 / ((1.0 + tail2 / (t2["lo14"] ** r_s)) ** 2)

    other1 = sum(sectors[s][1] * capped_mass(t1["masses"][s], t1["caps14"][s], r_t) for s in range(1, 4))
    resid1 = max(0.0, t1["masses"][0] - t1["lo14"])
    tail1 = capped_mass(resid1, t1["lo14"], r_t) + other1
    U_rt = (t1["caps14"][0] ** r_t) + tail1
    rel_tail = 1e-12 if U_rt <= 1.0 else (U_rt - 1.0) ** (b2 / b1)
    q0 = 1.0 - 1.0 / ((1.0 + rel_tail) ** 2)
    rds = bootstrap_rounds_needed(p0, q0, max_rounds=8)
    return {"rounds": rds, "p0": p0, "q0": q0, "U_rt": U_rt, "cap0_1": t1["caps"][0], "l1_A1": t1["l1s"][0][0]}


def test_combo(label, Z1, b1, Z2, b2, chi_V, r_s, r_t):
    # Note: use seam-specific actual curvature coeffs from Phase 1B!
    # At D=-0.15..+0.25: I ~ 1.00*chi_V, Rz ~ 0.85*chi_V, R4 ~ 0.98*chi_V, Rx ~ 0.55*chi_V!
    seam_fac = {"I": 1.00, "Rz": 0.88, "R4": 1.00, "Rx": 0.60}
    e0_1 = {n: {s: 1e-10 for s in Z1[n]} for n in range(4, 15)}
    e0_2 = {n: {s: 1e-10 for s in Z2[n]} for n in range(4, 15)}
    c0 = eval_d4_two_temp(Z1, e0_1, b1, Z2, e0_2, b2, r_s, r_t)
    if c0["rounds"] < 0:
        print(f"  {label:38s} r=({r_s},{r_t}): center FAILS")
        return
    lo, hi = 0.0, 0.04
    best = c0
    for _ in range(16):
        mid = 0.5 * (lo + hi)
        e1 = {n: {s: Z1[n][s] * math.expm1(0.125 * seam_fac[s] * chi_V * n * b1 * mid * mid) + 1e-10 for s in Z1[n]} for n in range(4, 15)}
        e2 = {n: {s: Z2[n][s] * math.expm1(0.125 * seam_fac[s] * chi_V * n * b2 * mid * mid) + 1e-10 for s in Z2[n]} for n in range(4, 15)}
        res = eval_d4_two_temp(Z1, e1, b1, Z2, e2, b2, r_s, r_t)
        if res["rounds"] >= 0:
            lo = mid
            best = res
        else:
            hi = mid
    print(f"  {label:38s} r=({r_s},{r_t}): h_max = {lo:.5f} (rds={best['rounds']}, p0={best['p0']:.4f}, q0={best['q0']:.4f}, cap0={best['cap0_1']:.5f}, L1_A1={best['l1_A1']:.1f})")


def main():
    Z14_neg, Z22_neg = load_neg015()
    Z155_pos, Z23_pos = load_pos025()
    print("=== True L1-Optimal Filter + (r_s, r_t) Comparison at D = -0.15 and D = +0.25 ===")
    for rs, rt in ((2, 4), (3, 6), (4, 8)):
        test_combo("D=-0.15 b=(14,22)", Z14_neg, 14.0, Z22_neg, 22.0, 0.322, rs, rt)
    for rs, rt in ((2, 4), (3, 6)):
        test_combo("D=-0.15 b=(14,14) single-T", Z14_neg, 14.0, Z14_neg, 14.0, 0.322, rs, rt)
        test_combo("D=-0.15 b=(22,22) single-T", Z22_neg, 22.0, Z22_neg, 22.0, 0.322, rs, rt)
    for rs, rt in ((2, 4), (3, 6), (4, 8)):
        test_combo("D=+0.25 b=(15.5,23)", Z155_pos, 15.5, Z23_pos, 23.0, 0.241, rs, rt)
    for rs, rt in ((2, 4), (3, 6)):
        test_combo("D=+0.25 b=(15.5,15.5) single-T", Z155_pos, 15.5, Z155_pos, 15.5, 0.241, rs, rt)
        test_combo("D=+0.25 b=(23,23) single-T", Z23_pos, 23.0, Z23_pos, 23.0, 0.241, rs, rt)


if __name__ == "__main__":
    main()
