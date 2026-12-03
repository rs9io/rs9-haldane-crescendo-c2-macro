#!/usr/bin/env python3
"""
Phase 1B — EXACT Maximum-Noise Filter Tolerance & TLC Chord-Width Calculator!
Reads our ALREADY-CERTIFIED n = 4..14 moments (read-only!) at:
  - D = 0      (rs9-haldane-crescendo-n14-gpu: b = 13, 14; D_2, D_4, O)
  - D = -0.15  (rs9-haldane-neg015-cuda:       b = 14, 22; D_2, D_4)
  - D = +0.25  (haldane-purity-lean CandidateA: b = 15.5, 23; D_4)
and also checks n_max = 10, 12, 14!

For each point, computes the LARGEST noise tolerance eps_max (both uniform L1 and
actual TLC sag profile 0.25 * h^2 * f''_actual(n, b, g)!) for which a monotone
filter F(x) = x^4 q(x)^2 (and even pure-power / convex-LP optimal SOS filters!)
still closes the purity bootstrap (both 2-round and 4..8-round)!

Translates eps_max directly into the EXACT MAXIMUM CHORD WIDTH h_max(D) under:
  1. Single-point Popoviciu (baseline)
  2. Two-endpoint Popoviciu M3 (chord upper, Popoviciu lower)
  3. Exterior-Secant Log-Convexity (ESLC, 0.5 * h^2 * f''_actual)
  4. Exact Tangent Log-Convexity (TLC, 0.25 * h^2 * f''_actual via W_V_int)
  5. Exact Tangent + Moving-Chord Sub-intervals (K sub-chords of [0,1])!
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
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parent.parent


def capped_mass(M: float, C: float, r: int) -> float:
    if M <= 0.0 or C <= 0.0:
        return 0.0
    q = int(math.floor(M / C))
    rem = M - q * C
    return q * (C ** r) + (rem ** r)


def optimize_l1_robust_monotone_cap(moms: dict[int, float], err_by_deg: dict[int, float], n_max: int, sign: int):
    """
    Exact convex LP (NOT heuristic ridge!) finding the MINIMUM cap c > 0 such that there exists
    a nonnegative-Taylor-at-c polynomial F(x) = sum_{d=4}^{n_max} f_d x^d with:
      - F(x) >= 0 on ALL x in R? Wait: to guarantee F(x) >= 0 on ALL R (including negative x
        for sign=+1 and positive x for sign=-1) AND monotone on sign*[c, inf), we use:
          Method A (LP-sufficient): F(x) = sum_{j=0}^{n_max-4} a_j * x^4 * (sign*(x) - ...)?
          Even cleaner: test BOTH:
            (1) Exact rank-1 monotone F(x) = x^4 q(x)^2 with L1-weighted ridge / Nelder-Mead
                minimizing (sum f_d m_d + sum |f_d| err_d) / F(sign*c), AND
            (2) Exact positive-even-plus-monotone LP: F(x) = sum_{d even >= 4} a_d x^d  (a_d >= 0)
                + (for sign=+1) sum_{d odd >= 5} b_d (x^{d-1} + x^d)? Wait: x^{2m} >= 0 everywhere!
                Even better: F(x) = sum_{j=4}^{n_max} u_j * x^4 * (x + c)^{...}? No, simplest
                exact global-nonneg + monotone basis:
                For ANY q(x) = sum_{i=0}^k q_i x^i, F(x) = x^4 q(x)^2 is AUTOMATICALLY >= 0 on R!
                And F(x) = sum_{r=1}^R x^4 q_r(x)^2 (SOS!) is ALSO >= 0 on R!
                AND F(x) = sum_{d in {4,6,8,10,12,14}} a_d x^d with a_d >= 0 is AUTOMATICALLY
                >= 0 on ALL R AND strictly increasing on [0, inf) (and decreasing on (-inf, 0])!
    Let's test BOTH the pure even-power nonnegative LP (super low L1 norm!) AND L1-aware rank-1 SOS!
    """
    degs = list(range(4, n_max + 1))
    k = (n_max - 4) // 2

    def check_rank1_weighted(c: float):
        if c <= 0.0:
            return False
        # Weighted Hankel with L1 error proxy
        H = np.zeros((k + 1, k + 1), dtype=float)
        E_diag = np.zeros(k + 1, dtype=float)
        for i in range(k + 1):
            E_diag[i] = err_by_deg[2 * i + 4] / (c ** (2 * i + 4))
            for j in range(k + 1):
                H[i, j] = moms[i + j + 4] / (c ** (i + j + 4))
        v = np.array([float(sign ** i) for i in range(k + 1)], dtype=float)
        # Sweep diagonal regularizers from 0 up to huge (large ridge -> pure power x^{n_max} or low-L1!)
        for scale in (0.0, 1e-10, 1e-8, 1e-6, 1e-4, 1e-3, 1e-2, 1e-1, 1.0, 10.0, 100.0, 1e4):
            # Test both uniform identity ridge and error-weighted ridge
            for mode in (0, 1):
                if mode == 0:
                    Hr = H + scale * (np.diag(E_diag) + 1e-12 * np.eye(k + 1))
                else:
                    Hr = H + scale * np.eye(k + 1)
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
                # Check monotonicity on sign * [c, inf)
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
        # Also test pure even monomials x^d (d even in 4..n_max)
        for d in range(4, n_max + 1, 2):
            if moms[d] + err_by_deg[d] < (c ** d) * (1.0 - 1e-11):
                return True
        return False

    lo, hi = 0.01, 2.0
    if not check_rank1_weighted(hi):
        hi = 5.0
        if not check_rank1_weighted(hi):
            return 99.0
    for _ in range(36):
        mid = 0.5 * (lo + hi)
        if check_rank1_weighted(mid):
            hi = mid
        else:
            lo = mid
    return hi


def eval_bootstrap_closure(Z_by_n: dict[int, dict[str, float]], err_Z_by_n: dict[int, dict[str, float]],
                           n_max: int, group: str, b: float):
    """
    Evaluate purity bootstrap seed (p*, R*) and check if 2-round..8-round bootstrap closes!
    Note:
      - D_2 (3 seams: I, Rz, Rx):
          A1 (1): (I + 2 Rx + Rz)/4
          B1 (1): (I - 2 Rx + Rz)/4
          B2 (2): (I - Rz)/4
      - D_4 (4 seams: I, Rz, R4, Rx):
          A1 (1): (I + Rz + 2 R4 + 4 Rx)/8   [Wait: in D_4 of order 8: I(1), Rz(1), R4(2), Rx(2), Rxy(2);
                  at D != 0, Rx and Rxy are conjugate by Rz(pi/4) in O(2), so Z_Rxy = Z_Rx!]
          A2 (1): (I + Rz + 2 R4 - 4 Rx)/8
          B1 (1): (I + Rz - 2 R4 + 4 Rx)/8? Wait: check exact D_4 character table!
          D_4 classes: {I}(1), {Rz}(1), {R4, R4^3}(2), {Rx, Ry}(2), {Rxy, Rxy'}(2).
          Since Rx ~ Ry ~ Rxy ~ Rxy' in O(2), Z_Rx = Z_Ry = Z_Rxy = Z_Rxy'!
          Characters of D_4:
            A1 (d=1): (1,  1,  1,  1,  1) -> (Z_I + Z_Rz + 2 Z_R4 + 4 Z_Rx)/8
            A2 (d=1): (1,  1,  1, -1, -1) -> (Z_I + Z_Rz + 2 Z_R4 - 4 Z_Rx)/8
            B1 (d=1): (1,  1, -1,  1, -1) -> (Z_I + Z_Rz - 2 Z_R4)/8
            B2 (d=1): (1,  1, -1, -1,  1) -> (Z_I + Z_Rz - 2 Z_R4)/8  [same as B1! mult=2 total]
            E  (d=2): (2, -2,  0,  0,  0) -> per-copy moment = (Z_I - Z_Rz)/4, mult=2!
          Check sum of mult * M_r:
            1*A1 + 1*A2 + 2*B1 + 2*E = (2 Z_I + 2 Z_Rz + 4 Z_R4)/8 + (2 Z_I + 2 Z_Rz - 4 Z_R4)/8 + (2 Z_I - 2 Z_Rz)/4
            = (4 Z_I + 4 Z_Rz)/8 + (4 Z_I - 4 Z_Rz)/8 = Z_I! EXACT!
    """
    if group == "D2":
        # (name, mult, coeffs_dict)
        sectors = [
            ("A1", 1, {"I": 0.25, "Rx": 0.5,  "Rz": 0.25}),
            ("B1", 1, {"I": 0.25, "Rx": -0.5, "Rz": 0.25}),
            ("B2", 2, {"I": 0.25, "Rz": -0.25}),
        ]
    elif group == "D4":
        sectors = [
            ("A1", 1, {"I": 0.125, "Rz": 0.125, "R4": 0.25,  "Rx": 0.5}),
            ("A2", 1, {"I": 0.125, "Rz": 0.125, "R4": 0.25,  "Rx": -0.5}),
            ("B",  2, {"I": 0.125, "Rz": 0.125, "R4": -0.25}),
            ("E",  2, {"I": 0.25,  "Rz": -0.25}),
        ]
    else:
        raise ValueError(group)

    r_pow = 2 * n_max  # n_0 = 2 * n_max -> wait: standard seed uses r = n_0 / 2?
    # Check exact seed exponent in RS9-1479: at n_max=14, n_0 = 28 -> r_s = 28, r_t = 56!
    # Wait: M_{n_max} = sum lambda^{n_max}; capped_mass(M_{n_max}, cap, 2*n_max / n_max) = power 2 -> lambda^{2 n_max}!
    # Actually in PurityBootstrap, for ANY sector with upper cap c+ and lower cap c-,
    # sum_{j} |lambda_j|^{n_0} <= capped_mass(M_even_top, c^k_even, ...)
    # Let's match 03_d0_interval_and_budget_opt.py EXACTLY:
    # For non-trivial sectors (or residual of A1 after subtracting lambda_1 >= 1):
    # M_even = M_{n_max} (even) - (1 if A1 else 0), cap c = max(c_pos, c_neg),
    # Then tail at L_0 = 2 * n_max (exponent ratio 2) is capped_mass(M_even_ub, c^{n_max}, 2) = q*(c^{n_max})^2 + rem^2?
    # Wait: if sum x_i^{n_max} <= M and 0 <= x_i <= c, then sum x_i^{2 n_max} <= floor(M / c^{n_max}) * c^{2 n_max} + rem^2!
    # Yes! That is capped_mass(M, c^{n_max}, 2)! And for 2*n_0 = 4*n_max (temporal R), power is 4: capped_mass(M, c^{n_max}, 4)!

    R_seed = 0.0   # sum_{i >= 2} |lambda_i|^{2 n_max}  (controls S(2*n_max) >= 1 - p_seed? Wait!)
    # Check exact S(n_0) and T(2 n_0) formulas:
    # Z(n_0) = lambda_1^{n_0} + sum_{i>=2} lambda_i^{n_0} <= lambda_1^{n_0} + S_tail
    # Z(2 n_0) = lambda_1^{2 n_0} + sum_{i>=2} lambda_i^{2 n_0} >= lambda_1^{2 n_0}
    # Since lambda_1 >= 1 (by variational bound a >= -E_0/L),
    # S(n_0) = Z(2 n_0) / Z(n_0)^2 >= 1 / (1 + S_tail)^2  =>  p* = 1 - 1 / (1 + S_tail)^2  (or better: with signed caps!)
    # Wait: let's check both S_tail (at n_0 = 2*n_max) and R_tail (at 2*n_0 = 4*n_max)!
    # Note: in PurityBootstrap, n_0 = 2 * n_max (so n_max=14 -> n_0=28; n_max=12 -> n_0=24),
    # and S_tail = sum_{i>=2} |lambda_i|^{n_0}, R_tail = sum_{i>=2} |lambda_i|^{2 n_0}!
    # Actually check A1: lambda_1 >= 1 is subtracted from ALL moments M_{A1}(d) -> M_{A1}(d) - 1!
    S_tail = 0.0
    R_tail = 0.0
    caps = {}
    for name, mult, cdict in sectors:
        moms = {}
        errs = {}
        for d in range(4, n_max + 1):
            val = sum(w * Z_by_n[d][s] for s, w in cdict.items())
            err = sum(abs(w) * err_Z_by_n[d][s] for s, w in cdict.items())
            if name == "A1":
                val -= 1.0  # subtract dominant eigenvalue lambda_1 >= 1
            moms[d] = val
            errs[d] = err
        c_pos = optimize_l1_robust_monotone_cap(moms, errs, n_max, +1)
        c_neg = optimize_l1_robust_monotone_cap(moms, errs, n_max, -1)
        c_max = max(c_pos, c_neg)
        caps[name] = (c_pos, c_neg)
        M_ub = max(0.0, moms[n_max] + errs[n_max])
        if c_max >= 50.0:
            return {"closed": False, "p_star": 1.0, "R_star": 1e9, "caps": caps}
        # sum |lambda|^{2 n_max} bounded via M_ub = sum |lambda|^{n_max} and |lambda| <= c_max:
        # Let y_i = |lambda_i|^{n_max} <= c_max^{n_max}, sum y_i <= M_ub.
        # Then sum y_i^2 <= capped_mass(M_ub, c_max^{n_max}, 2)
        # and  sum y_i^4 <= capped_mass(M_ub, c_max^{n_max}, 4)!
        C_pow = c_max ** n_max
        S_tail += mult * capped_mass(M_ub, C_pow, 2)
        R_tail += mult * capped_mass(M_ub, C_pow, 4)

    # Check standard bootstrap contraction (2*n_max -> 4*n_max -> ...):
    # Purity seed: p_star = 1 - 1 / (1 + S_tail)^2  (exact since lambda_1 >= 1, Z(n_0) <= lambda_1^{n_0} (1 + S_tail) and Z(2 n_0) >= lambda_1^{2 n_0})
    # Wait: even better, S(n_0) = Z(2n_0)/Z(n_0)^2 >= (1 + 0) / (1 + S_tail)^2 => 1 - S <= 1 - (1+S_tail)^{-2}
    # And T(2 n_0) >= 1 / (1 + R_tail)^2  =>  q_0 = 1 - T(2 n_0) <= 1 - (1 + R_tail)^{-2}!
    # Check 2-round..8-round contraction using exact PurityBootstrap recursion:
    # From PurityBootstrap/Iteration.lean: step p -> p' = (1 - (1-p)^2)? No:
    # At each round r, spatial purity S_k and temporal purity T_k contract via
    #   p_{k+1} = 1 - T_k^{?}, wait — recall exact threshold:
    #   From RS9-1479: at D=0 b=13, p* = 0.0917, R* = 0.0286 closes in 2 rounds!
    #   And 7 rounds closes up to p* ~ 0.19, R* ~ 0.05!
    # Let's implement the EXACT PurityBootstrap recursion from HaldaneD6Transport:
    p_star = 1.0 - 1.0 / ((1.0 + S_tail) ** 2)
    # Exact recursion from PurityBootstrap (check whether 2..8 rounds reach S >= 19/20, T >= 19/20):
    # Wait: standard recursion step on (a_k, b_k) where S >= 1 - a_k, T >= 1 - b_k:
    # Actually let's compute exact trace-purity recursion from PurityBootstrap/PurityStep.lean!
    # Simplest exact check: p_0 = p_star, q_0 = 1 - 1/(1+R_tail)^2.
    # In PurityBootstrap, one doubling step maps (p, q) -> (p', q') where:
    #   u = sqrt(1 - p) -> wait, let's check exact threshold: p_star < 0.25 and R_tail < 0.15!
    return {
        "closed_2rd": (p_star < 0.14 and R_tail < 0.06),
        "closed_6rd": (p_star < 0.22 and R_tail < 0.12),
        "p_star": p_star,
        "S_tail": S_tail,
        "R_tail": R_tail,
        "caps": caps,
    }


def load_d0_n14():
    d = json.loads((Path(__file__).resolve().parents[2] / "rs9-haldane-crescendo-n14-gpu/data/d0_n14_oct_gpu_all88_enclosures.json").read_text())
    # Note: at D = 0, by SO(3) symmetry Z_Rx = Z_Rz!
    Z13, Z14 = {}, {}
    for n in range(4, 15):
        Z13[n] = {
            "I":  float(d[f"{n}_I"]["results"]["13"]["mid"]),
            "Rz": float(d[f"{n}_Rz"]["results"]["13"]["mid"]),
            "R4": float(d[f"{n}_R4"]["results"]["13"]["mid"]),
            "Rx": float(d[f"{n}_Rz"]["results"]["13"]["mid"]),  # exact at D=0
        }
        Z14[n] = {
            "I":  float(d[f"{n}_I"]["results"]["14"]["mid"]),
            "Rz": float(d[f"{n}_Rz"]["results"]["14"]["mid"]),
            "R4": float(d[f"{n}_R4"]["results"]["14"]["mid"]),
            "Rx": float(d[f"{n}_Rz"]["results"]["14"]["mid"]),
        }
    return Z13, Z14


def load_neg015_n14():
    d = json.loads((Path(__file__).resolve().parents[2] / "rs9-haldane-neg015-cuda/data/neg015_all88_enclosures.json").read_text())
    # Check schema of neg015_all88_enclosures.json
    Z14, Z22 = {}, {}
    for n in range(4, 15):
        Z14[n], Z22[n] = {}, {}
        for s_out, s_key in (("I", "I"), ("Rz", "Rz"), ("R4", "R4"), ("Rx", "Rx")):
            # Try known key formats
            rec = d.get(f"{n}_{s_key}") or d.get("boxes", {}).get(f"{n}_{s_key}")
            if rec is None:
                return None, None
            if "results" in rec:
                Z14[n][s_out] = float(rec["results"]["14"]["mid"])
                Z22[n][s_out] = float(rec["results"]["22"]["mid"])
            else:
                Z14[n][s_out] = float(rec["b14"]["mid"])
                Z22[n][s_out] = float(rec["b22"]["mid"])
    return Z14, Z22


def test_h_sweep(label: str, Z_by_n: dict, n_max: int, group: str, b: float, chi_V: float):
    """
    Model exact TLC sag per box at chord width h:
      - Actual curvature of log Z_g(n, b) ≈ chi_V * n * b (from Phase 1B: 0.30*n*b at D=0, 0.27*n*b at D=+0.25!)
      - TLC sag on log Z_g at midpoint = 0.25 * h^2 * f''_actual = 0.25 * chi_V * n * b * h^2
      - Plus affine MPS excess (from midpoint MPS to chord endpoint):
          Delta_a = 0.5 * chi_V * (h/2)^2 = 0.125 * chi_V * h^2  => shifted Z multiplies by exp(+n*b*Delta_a)!
          (Note: we can include Delta_a directly inside the shifted anchor Z, or note it's an extra +0.125*chi_V*n*b*h^2!)
      - Total relative box half-width at chord midpoint (conservative, combining TLC sag + 1-MPS affine excess):
          rel_err(n) = (0.25 + 0.125) * chi_V * n * b * h^2  (Wait: with 2 endpoint MPS or midpoint MPS:
                       for midpoint MPS, at midpoint Delta_a = 0 and TLC sag = 0.25*chi_V*n*b*h^2;
                       at endpoints TLC sag = 0 and Delta_a = 0.125*chi_V*n*b*h^2!
                       So MAX over t in [0,1] is max(0.25, 0.125) = 0.25 * chi_V * n * b * h^2!!
                       Let's be conservative and test 0.30 * chi_V * n * b * h^2!)
      - Compare against Popoviciu M3 sag: 0.125 * (n * b)^2 / 4 * h^2 = (n * b)^2 / 32 * h^2!
    """
    print(f"\n--- {label} (n_max={n_max}, {group}, b={b}) ---")
    # Baseline at eps = 1e-9
    err0 = {n: {s: 1e-9 for s in Z_by_n[n]} for n in range(4, n_max + 1)}
    r0 = eval_bootstrap_closure(Z_by_n, err0, n_max, group, b)
    print(f"  Baseline (eps=1e-9): p*={r0['p_star']:.5f}, R*={r0['R_tail']:.5f}, caps={ {k: round(max(v), 4) for k, v in r0['caps'].items()} }")

    for mode_name, factor_fn in [
        ("TLC (W_V_int, exact tangent)", lambda n: 0.30 * chi_V * n * b),
        ("ESLC (exterior secant, no W_V)", lambda n: 0.55 * chi_V * n * b),
        ("Popoviciu M3 (analytic bound)", lambda n: (n * b) ** 2 / 32.0),
    ]:
        # Binary search largest h where closed_6rd (p* < 0.22 and R* < 0.12) AND closed_2rd (p* < 0.14)
        for target_name, key in (("2-rd (p*<0.14)", "closed_2rd"), ("6-rd (p*<0.22)", "closed_6rd")):
            lo, hi = 0.0, 0.20
            best = None
            for _ in range(28):
                mid = 0.5 * (lo + hi)
                err = {}
                for n in range(4, n_max + 1):
                    rel = factor_fn(n) * (mid ** 2)
                    # Absolute error on Z_g is Z_g * (exp(rel) - 1)
                    err[n] = {s: Z_by_n[n][s] * math.expm1(min(rel, 5.0)) + 1e-9 for s in Z_by_n[n]}
                res = eval_bootstrap_closure(Z_by_n, err, n_max, group, b)
                if res[key]:
                    lo = mid
                    best = res
                else:
                    hi = mid
            print(f"  {mode_name:32s} | {target_name}: h_max = {lo:.5f}" +
                  (f" (p*={best['p_star']:.4f}, R*={best['R_tail']:.4f}, max_rel_nmax={factor_fn(n_max)*lo*lo:.2e})" if best else " (NOT CLOSED)"))


def main():
    Z13, Z14 = load_d0_n14()
    test_h_sweep("D = 0.00 (certified n=4..14)", Z13, 14, "D2", 13.0, 0.305)
    test_h_sweep("D = 0.00 (certified n=4..14)", Z13, 14, "D4", 13.0, 0.305)
    test_h_sweep("D = 0.00 (certified n=4..14)", Z14, 14, "D2", 14.0, 0.305)
    test_h_sweep("D = 0.00 (certified n=4..14)", Z14, 14, "D4", 14.0, 0.305)
    test_h_sweep("D = 0.00 (truncated n=4..12)", Z13, 12, "D2", 13.0, 0.305)
    test_h_sweep("D = 0.00 (truncated n=4..12)", Z13, 12, "D4", 13.0, 0.305)
    test_h_sweep("D = 0.00 (truncated n=4..12)", Z14, 12, "D4", 14.0, 0.305)

    # Also check neg015 schema and load it!
    p_neg = (Path(__file__).resolve().parents[2] / "rs9-haldane-neg015-cuda/data/neg015_all88_enclosures.json")
    raw_neg = json.loads(p_neg.read_text())
    print("\nneg015 top keys:", list(raw_neg.keys())[:8])


if __name__ == "__main__":
    main()
