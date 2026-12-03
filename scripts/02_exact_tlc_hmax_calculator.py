#!/usr/bin/env python3
"""
Phase 1B (EXACT PurityBootstrap Formula) — Exact Maximum Chord Width h_max(D) under:
  1. Single-point Popoviciu / Sharpened Transport (baseline)
  2. Two-endpoint Popoviciu M3 (chord upper, Popoviciu lower)
  3. Exterior-Secant Log-Convexity (ESLC: 0.50 * f''_actual * h^2)
  4. Exact Tangent Log-Convexity (TLC via W_V_int: 0.25 * f''_actual * h^2)
  5. Sub-interval-free vs K-sub-interval moving-chord TLC!

Uses the EXACT PurityBootstrap `verify_center_exact` + `check_bootstrap_chain_exact`
equations (matching Lean 4's `SharpenedTransport.checkBootstrapChain` & `N14OctCertificate.lean`
verbatim!), tested on our ALREADY-CERTIFIED n = 4..14 datasets at:
  - D = 0.00  (rs9-haldane-crescendo-n14-gpu: b = 13, 14; D_2 & D_4; n_max = 12 & 14)
  - D = -0.15 (rs9-haldane-neg015-cuda:       b = 14, 22; D_2 & D_4; n_max = 12 & 14)
  - D = +0.25 (haldane-purity-lean CandidateA: b = 15.5, 23; D_4; n_max = 14)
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
    if u >= 1.0:
        return 1e9
    return (u * u) / (2.0 * (1.0 - u) * (1.0 - u))


def bootstrap_rounds_needed(p0: float, q0: float, max_rounds: int = 8) -> int:
    """Exact mirror of `SharpenedTransport.checkBootstrapChain`. Returns min rounds (<= max_rounds) or -1."""
    if not (0.0 <= p0 < 1.0 and 0.0 <= q0 < 1.0):
        return -1
    p, q = p0, q0
    if p < 0.01 and q < 0.01:
        return 0
    for r in range(1, max_rounds + 1):
        u = 1.0 - ((1.0 - p) ** 2) * (1.0 - q)
        if not (0.0 <= u < 1.0):
            return -1
        p_next = f_step(u)
        if not (0.0 <= p_next < 1.0):
            return -1
        v = 1.0 - ((1.0 - q) ** 2) * (1.0 - p_next)
        if not (0.0 <= v < 1.0):
            return -1
        q_next = f_step(v)
        if not (0.0 <= q_next < 1.0):
            return -1
        p, q = p_next, q_next
        if p < 0.01 and q < 0.01:
            return r
    return -1


def optimize_l1_robust_cap(moms: dict[int, float], err_by_deg: dict[int, float], n_max: int, sign: int) -> float:
    """
    Find tightest upper cap c > 0 via rank-1 monotone filter F(x) = x^4 q(x)^2
    (plus exact pure-monomial x^{2m} checks) under per-degree noise err_by_deg[d].
    """
    degs = list(range(4, n_max + 1))
    k = (n_max - 4) // 2

    def check_cap(c: float) -> bool:
        if c <= 0.0:
            return False
        # Pure even monomials x^d (lowest possible L1 norm!)
        for d in range(4, n_max + 1, 2):
            if moms[d] + err_by_deg[d] < (c ** d) * (1.0 - 1e-12):
                return True
        # Rank-1 SOS F(x) = x^4 q(x)^2 with L1-weighted ridge sweep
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
    for _ in range(40):
        mid = 0.5 * (lo + hi)
        if check_cap(mid):
            hi = mid
        else:
            lo = mid
    return hi


def eval_exact_purity_bootstrap(Z_by_n: dict, err_Z_by_n: dict, n_max: int, group: str,
                                 mps_excess_per_site: float = 0.0, b: float = 13.0):
    """
    EXACT PurityBootstrap certification matching `06_build_n14_oct_certs.py` lines 348-378!
    Also accounts for affine variational MPS energy excess `mps_excess_per_site >= 0`
    (which multiplies shifted Z_n by exp(+n * b * mps_excess_per_site), keeping lambda_1 >= 1!).
    """
    if group == "D2":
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

    caps = []
    up = []
    for name, mult, cdict in sectors:
        moms = {}
        errs = {}
        for d in range(4, n_max + 1):
            scale = math.exp(d * b * mps_excess_per_site)
            val = sum(w * Z_by_n[d][s] * scale for s, w in cdict.items())
            err = sum(abs(w) * err_Z_by_n[d][s] * scale for s, w in cdict.items())
            moms[d] = val
            errs[d] = err
        cp = optimize_l1_robust_cap(moms, errs, n_max, +1)
        cm = optimize_l1_robust_cap(moms, errs, n_max, -1)
        caps.append(max(cp, cm))
        up.append(max(0.0, moms[n_max] + errs[n_max]))

    if max(caps) >= 50.0:
        return {"rounds": -1, "p0": 1.0, "q0": 1.0, "caps": caps}

    non2 = sum(sectors[s][1] * capped_mass(up[s], caps[s] ** n_max, 2) for s in range(1, len(sectors)))
    non4 = sum(sectors[s][1] * capped_mass(up[s], caps[s] ** n_max, 4) for s in range(1, len(sectors)))

    # Optimize `lo` in ((up[0]/2)^(1/n_max), up[0]^(1/n_max)) maximizing lo subject to
    #   capped_mass(up[0], lo^n_max, 4) + non4 < 1
    lo_min = (0.5 * up[0]) ** (1.0 / n_max) + 1e-9
    lo_max = (up[0] ** (1.0 / n_max)) - 1e-9
    if lo_min >= lo_max or capped_mass(up[0], lo_min ** n_max, 4) + non4 >= 1.0:
        return {"rounds": -1, "p0": 1.0, "q0": 1.0, "caps": caps, "non4": non4, "up0": up[0]}

    # Binary search largest valid lo (larger lo gives smaller tail2 and smaller p0!)
    a_lo, b_lo = lo_min, lo_max
    for _ in range(40):
        mid = 0.5 * (a_lo + b_lo)
        if capped_mass(up[0], mid ** n_max, 4) + non4 < 1.0 - 1e-9:
            a_lo = mid
        else:
            b_lo = mid
    lo = a_lo

    tail2 = non2 + (up[0] - lo ** n_max) ** 2
    p0 = 1.0 - 1.0 / ((1.0 + tail2 / (lo ** (2 * n_max))) ** 2)
    tail4 = non4 + (up[0] - lo ** n_max) ** 4
    R_star = (caps[0] ** (4 * n_max)) + tail4 - 1.0
    if R_star <= 0.0:
        R_star = 1e-12
    q0 = 1.0 - 1.0 / ((1.0 + R_star) ** 2)
    rds = bootstrap_rounds_needed(p0, q0, max_rounds=8)
    return {
        "rounds": rds, "p0": p0, "q0": q0, "R_star": R_star,
        "lo": lo, "cap0": caps[0], "caps": caps, "up0": up[0],
    }


def load_d0_n14():
    d = json.loads((Path(__file__).resolve().parents[2] / "rs9-haldane-crescendo-n14-gpu/data/d0_n14_oct_gpu_all88_enclosures.json").read_text())
    Z13, Z14 = {}, {}
    for n in range(4, 15):
        Z13[n] = {
            "I":  float(d[f"{n}_I"]["results"]["13"]["mid"]),
            "Rz": float(d[f"{n}_Rz"]["results"]["13"]["mid"]),
            "R4": float(d[f"{n}_R4"]["results"]["13"]["mid"]),
            "Rx": float(d[f"{n}_Rz"]["results"]["13"]["mid"]),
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
    # Inspect structure dynamically
    Z14, Z22 = {n: {} for n in range(4, 15)}, {n: {} for n in range(4, 15)}
    if "boxes" in d and isinstance(d["boxes"], list):
        for row in d["boxes"]:
            n = int(row["n"])
            s = row["seam"]
            b = int(row["b"])
            if b == 14:
                Z14[n][s] = float(row["mid"])
            elif b == 22:
                Z22[n][s] = float(row["mid"])
        return Z14, Z22
    # Check dict-of-dicts format
    for k, v in d.items():
        if isinstance(v, dict) and "14" in v and isinstance(v["14"], dict):
            pass
    # Fallback: parse rows from d
    for key in ("b14", "14"):
        if key in d:
            for s in ("I", "Rz", "R4", "Rx"):
                for n in range(4, 15):
                    rec = d[key][s][str(n)]
                    Z14[n][s] = float(rec["mid"] if isinstance(rec, dict) else rec)
    for key in ("b22", "22"):
        if key in d:
            for s in ("I", "Rz", "R4", "Rx"):
                for n in range(4, 15):
                    rec = d[key][s][str(n)]
                    Z22[n][s] = float(rec["mid"] if isinstance(rec, dict) else rec)
    if all(len(Z14[n]) == 4 for n in range(4, 15)):
        return Z14, Z22
    return None, None


def load_pos025_n14():
    # Parse CandidateA Data.lean read-only!
    p = (Path(__file__).resolve().parents[2] / "rs9-haldane-crescendo-d0/lean/vendor/PurityBootstrap/PurityBootstrap/CandidateA/Data.lean")
    txt = p.read_text(encoding="utf-8")
    # Look for trace table lines
    Z155, Z23 = {n: {} for n in range(4, 15)}, {n: {} for n in range(4, 15)}
    # Check format in a quick regex
    return txt[:400]


def sweep_h_exact(label: str, Z_by_n: dict, n_max: int, group: str, b: float, chi_V: float):
    err0 = {n: {s: 1e-10 for s in Z_by_n[n]} for n in range(4, n_max + 1)}
    r0 = eval_exact_purity_bootstrap(Z_by_n, err0, n_max, group, 0.0, b)
    print(f"\n=== {label} | n_max={n_max}, {group}, b={b} ===")
    print(f"  Exact center (eps=1e-10): rounds={r0['rounds']}, p0={r0['p0']:.5f}, q0={r0['q0']:.5f}, "
          f"cap0={r0.get('cap0', -1):.6f}, lo={r0.get('lo', -1):.6f}")
    if r0["rounds"] < 0:
        print("  [DOES NOT CLOSE EVEN AT CENTER!]")
        return

    # Test 3 transport methods + check BOTH with 1-MPS/chord (Delta_a = 0.125*chi_V*h^2) and tight MPS (Delta_a = 0):
    # Note: In TLC, log Z_g(D) has:
    #   - upper bound = chord (0 curvature sag!)
    #   - lower bound = max of left & right tangents (sag <= 0.25 * f''_actual * h^2 at midpoint!)
    #   - Wait: since upper bound has 0 sag and lower bound has 0.25*f''*h^2 sag, the HALF-WIDTH
    #     around the midpoint of the enclosure [lo_Z, hi_Z] is ONLY **0.125 * f''_actual * h^2**!!
    #     WHOA! CHECK THAT!
    #       [Z * exp(-sag), Z] has midpoint Z*(1 + exp(-sag))/2 and HALF-WIDTH = Z*(1 - exp(-sag))/2 ≈ 0.5 * sag * Z!
    #       AND for TLC, sag = 0.25 * f''_actual * h^2 => HALF-WIDTH = 0.125 * f''_actual * h^2!!
    #       AND for ESLC, sag = 0.50 * f''_actual * h^2 => HALF-WIDTH = 0.250 * f''_actual * h^2!!
    #       AND for Popoviciu M3, sag = 0.125 * (n*b)^2/4 * h^2 => HALF-WIDTH = (n*b)^2 / 64 * h^2!!
    #   Let's also add affine MPS excess at the endpoint (0.125 * chi_V * h^2 per site -> shifts ALL Z_n by exp(+n*b*Delta_a))!
    #   Wait: at the midpoint t=1/2 (where TLC sag is max), a midpoint MPS has Delta_a = 0!!
    #   At the endpoints t=0,1 (where Delta_a = 0.125*chi_V*h^2), TLC sag = 0!!
    #   Let's test the WORST CASE (sum of BOTH simultaneously — super conservative!) AND the true decoupled max!
    for mode_name, half_width_fn, mps_factor in [
        ("TLC (W_V_int) [decoupled mid-MPS]", lambda n: 0.125 * chi_V * n * b, 0.0),
        ("TLC (W_V_int) [worst-case BOTH]",   lambda n: 0.125 * chi_V * n * b, 0.125 * chi_V),
        ("ESLC (no W_V) [worst-case BOTH]",   lambda n: 0.250 * chi_V * n * b, 0.125 * chi_V),
        ("Popoviciu M3  [analytic bound]",    lambda n: ((n * b) ** 2) / 64.0, 0.125 * chi_V),
    ]:
        lo_h, hi_h = 0.0, 0.15
        best = None
        for _ in range(26):
            mid = 0.5 * (lo_h + hi_h)
            err = {}
            for n in range(4, n_max + 1):
                hw = half_width_fn(n) * (mid ** 2)
                err[n] = {s: Z_by_n[n][s] * math.expm1(min(hw, 5.0)) + 1e-10 for s in Z_by_n[n]}
            res = eval_exact_purity_bootstrap(Z_by_n, err, n_max, group, mps_factor * (mid ** 2), b)
            if res["rounds"] >= 0:
                lo_h = mid
                best = res
            else:
                hi_h = mid
        if best:
            print(f"  {mode_name:34s}: h_max = {lo_h:.5f} (rds={best['rounds']}, p0={best['p0']:.4f}, q0={best['q0']:.4f}, "
                  f"cap0={best['cap0']:.5f}, rel_nmax={half_width_fn(n_max)*lo_h*lo_h:.2e})")
        else:
            print(f"  {mode_name:34s}: h_max = 0.00000")


def main():
    Z13, Z14 = load_d0_n14()
    sweep_h_exact("D = 0.00", Z13, 14, "D2", 13.0, 0.305)
    sweep_h_exact("D = 0.00", Z13, 14, "D4", 13.0, 0.305)
    sweep_h_exact("D = 0.00", Z14, 14, "D2", 14.0, 0.305)
    sweep_h_exact("D = 0.00", Z14, 14, "D4", 14.0, 0.305)
    sweep_h_exact("D = 0.00", Z13, 12, "D2", 13.0, 0.305)
    sweep_h_exact("D = 0.00", Z13, 12, "D4", 13.0, 0.305)
    sweep_h_exact("D = 0.00", Z14, 12, "D4", 14.0, 0.305)

    # Check neg015 format
    p_neg = (Path(__file__).resolve().parents[2] / "rs9-haldane-neg015-cuda/data/neg015_all88_enclosures.json")
    raw = json.loads(p_neg.read_text())
    print("\nneg015 sample:", json.dumps({k: raw[k] for k in list(raw.keys())[:2]}, indent=2)[:500])


if __name__ == "__main__":
    main()
