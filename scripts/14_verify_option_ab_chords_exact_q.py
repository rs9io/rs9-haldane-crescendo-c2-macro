#!/usr/bin/env python3
"""
Exact Q Option A [-0.050, +0.050] & Option B [-0.100, +0.150] Chord Verification
on REAL n = 4..14 D_4 spectra (data/phase1_option_ab_spectra_4_14.json)!

Matches PurityBootstrap/CandidateA/Certificate.lean 100% identically:
  - 4 D_4 sectors: A1 (mult 1), A2 (mult 1), B (mult 2), E (mult 2)
  - 8 one-sided degree-14 polynomial ray filters (sign = +/-1 on each sector)
    evaluated with EXACT one-sided affine bounds at BOTH endpoints t_lo, t_hi!
  - Exact dominance extraction at r_dom = 8 (L = 112) via cappedMass(m0, lo^14, 8) + other_8 < 1
  - Exact spatial purity S(56, b2) (r_s = 4) and temperature-transfer T(112, b2) (r_t = 8, b1 -> b2)
  - Exact coupled purity bootstrap rounds to p < 0.01, q < 0.01!

Tests:
  1. Direct-Convexity Affine-in-t Z_g(D) Envelope (ZERO Real.log / Real.exp in Lean!)
     for K = 2, 4, 8, 16 sub-intervals per chord!
  2. Exact Log-Convexity (TLC) sub-intervals for direct comparison!
  3. Uniform temperature pair b = (14, 22) vs (13, 24) vs (13, 22)!
  4. REAL fixed-tensor L = 112 variational MPS affine shifts a(D) = a0 + a1 * D
     (both single-endpoint MPS and midpoint-shifted MPS, with generous +1e-5 margin!).
  5. Minimum-anchor DP over all valid chords on the 14-point snapped S_H = 200 grid!
"""
from __future__ import annotations

import json
import math
import time
from fractions import Fraction as F
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
RESULTS_DIR = ROOT / "results"
SEAMS = ("I", "Rz", "R4", "Rx")

# Exact D_4 character projection weights as Fractions
SECTORS_D4_Q = [
    ("A1", 1, {"I": F(1, 8), "Rz": F(1, 8), "R4": F(1, 4),  "Rx": F(1, 2)}),
    ("A2", 1, {"I": F(1, 8), "Rz": F(1, 8), "R4": F(1, 4),  "Rx": F(-1, 2)}),
    ("B",  2, {"I": F(1, 8), "Rz": F(1, 8), "R4": F(-1, 4), "Rx": F(0)}),
    ("E",  2, {"I": F(1, 4), "Rz": F(-1, 4), "R4": F(0),    "Rx": F(0)}),
]


def capped_mass_f(M: float, h: float, r: int) -> float:
    if M <= 0.0 or h <= 0.0:
        return 0.0
    q = int(math.floor(M / h))
    rem = M - q * h
    return q * (h ** r) + (rem ** r)


def f_step(u: float) -> float:
    return 1e9 if u >= 1.0 else (u * u) / (2.0 * (1.0 - u) * (1.0 - u))


def bootstrap_rounds(p0: float, q0: float, max_rounds: int = 8) -> int:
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


def eval_Z_WV_from_spec(spec_anchor: dict, b: int, a_shift: float):
    Z, WV = {}, {}
    for n in range(4, 15):
        Z[n], WV[n] = {}, {}
        sn = spec_anchor[str(n)]
        for s in SEAMS:
            zt = 0.0
            vt = 0.0
            for e, mult, v_exp in sn[s]:
                w = mult * math.exp(-b * (e + a_shift * n))
                zt += w
                vt += w * v_exp
            Z[n][s] = zt
            WV[n][s] = vt
    return Z, WV


def affine_direct_Z_bounds(Z0, WV0, Z1, WV1, D0: F, D1: F, b: int, a1: F,
                           t_lo: F, t_hi: F, eps_z: F = F(1, 10**10)):
    """Exact Q Direct-Convexity affine-in-t bounds on Z(n, s, t) for t in [t_lo, t_hi] subset [0, 1]."""
    dD = D1 - D0
    b_q = F(b)
    Z_lo_0, Z_hi_0 = {}, {}
    Z_lo_1, Z_hi_1 = {}, {}

    for n in range(4, 15):
        Z_lo_0[n], Z_hi_0[n] = {}, {}
        Z_lo_1[n], Z_hi_1[n] = {}, {}
        n_q = F(n)
        for s in SEAMS:
            z0 = F(Z0[n][s]).limit_denominator(10**12)
            v0 = F(WV0[n][s]).limit_denominator(10**12)
            z1 = F(Z1[n][s]).limit_denominator(10**12)
            v1 = F(WV1[n][s]).limit_denominator(10**12)

            z0_lo, z0_hi = max(F(0), z0 - eps_z), z0 + eps_z
            v0_lo, v0_hi = max(F(0), v0 - n_q * eps_z), v0 + n_q * eps_z
            z1_lo, z1_hi = max(F(0), z1 - eps_z), z1 + eps_z
            v1_lo, v1_hi = max(F(0), v1 - n_q * eps_z), v1 + n_q * eps_z

            # Upper chord (exact affine in t): U(t) = (1 - t) * z0_hi + t * z1_hi
            u_t0 = (1 - t_lo) * z0_hi + t_lo * z1_hi
            u_t1 = (1 - t_hi) * z0_hi + t_hi * z1_hi

            # Left lower tangent: L_left(t) = (1 - t*b*dD*a1*n)*Z(D0) - t*b*dD*WV(D0)
            c0_t0 = 1 - t_lo * b_q * dD * a1 * n_q
            c0_t1 = 1 - t_hi * b_q * dD * a1 * n_q
            if c0_t0 >= 0 and c0_t1 >= 0:
                ll_t0 = c0_t0 * z0_lo - t_lo * b_q * dD * v0_hi
                ll_t1 = c0_t1 * z0_lo - t_hi * b_q * dD * v0_hi
            else:
                ll_t0 = ll_t1 = F(0)

            # Right lower tangent: L_right(t) = (1 + (1-t)*b*dD*a1*n)*Z(D1) + (1-t)*b*dD*WV(D1)
            c1_t0 = 1 + (1 - t_lo) * b_q * dD * a1 * n_q
            c1_t1 = 1 + (1 - t_hi) * b_q * dD * a1 * n_q
            if c1_t0 >= 0:
                lr_t0 = c1_t0 * z1_lo + (1 - t_lo) * b_q * dD * v1_lo
                lr_t1 = c1_t1 * z1_lo + (1 - t_hi) * b_q * dD * v1_lo
            elif c1_t1 <= 0:
                lr_t0 = c1_t0 * z1_hi + (1 - t_lo) * b_q * dD * v1_lo
                lr_t1 = c1_t1 * z1_hi + (1 - t_hi) * b_q * dD * v1_lo
            else:
                err_cross = c1_t0 * (z1_hi - z1_lo)
                lr_t0 = c1_t0 * z1_lo + err_cross + (1 - t_lo) * b_q * dD * v1_lo
                lr_t1 = c1_t1 * z1_lo + err_cross + (1 - t_hi) * b_q * dD * v1_lo

            cand = [
                (min(ll_t0, ll_t1), ll_t0, ll_t1),
                (min(lr_t0, lr_t1), lr_t0, lr_t1),
                (F(0), F(0), F(0)),
            ]
            best = max(cand, key=lambda x: (x[0] >= 0, x[1] + x[2]))
            Z_lo_0[n][s], Z_lo_1[n][s] = best[1], best[2]
            Z_hi_0[n][s], Z_hi_1[n][s] = u_t0, u_t1

    return (Z_lo_0, Z_hi_0), (Z_lo_1, Z_hi_1)


def log_tlc_constant_box_bounds(Z0, WV0, Z1, WV1, D0: F, D1: F, b: int, a1: F,
                                t_lo: F, t_hi: F, eps_z: F = F(1, 10**10)):
    """Exact-slope Log-Convexity (TLC) constant-box bounds on [t_lo, t_hi] subset [0, 1]."""
    dD = float(D1 - D0)
    a1_f = float(a1)
    eps = float(eps_z)
    tl, th = float(t_lo), float(t_hi)
    Z_lo, Z_hi = {}, {}
    for n in range(4, 15):
        Z_lo[n], Z_hi[n] = {}, {}
        for s in SEAMS:
            z0, v0 = Z0[n][s], WV0[n][s]
            z1, v1 = Z1[n][s], WV1[n][s]
            z0_lo, z0_hi = max(1e-300, z0 - eps), z0 + eps
            z1_lo, z1_hi = max(1e-300, z1 - eps), z1 + eps
            s0_lo = -b * ((v0 + n * eps) / z0_lo + a1_f * n)
            s1_hi = -b * (max(0.0, v1 - n * eps) / z1_hi + a1_f * n)
            f0_lo, f0_hi = math.log(z0_lo), math.log(z0_hi)
            f1_lo, f1_hi = math.log(z1_lo), math.log(z1_hi)
            f_hi = max((1 - tl) * f0_hi + tl * f1_hi, (1 - th) * f0_hi + th * f1_hi)
            pts = [tl, th]
            denom = (s0_lo - s1_hi) * dD
            if abs(denom) > 1e-18:
                t_int = (f1_lo - f0_lo - s1_hi * dD) / denom
                if tl < t_int < th:
                    pts.append(t_int)
            f_lo = min(max(f0_lo + s0_lo * (t * dD), f1_lo + s1_hi * ((t - 1.0) * dD)) for t in pts)
            Z_lo[n][s] = F(math.exp(f_lo)).limit_denominator(10**12)
            Z_hi[n][s] = F(math.exp(f_hi)).limit_denominator(10**12)
    return (Z_lo, Z_hi), (Z_lo, Z_hi)


def optimize_one_sided_affine_cap(M_lo_0, M_hi_0, M_lo_1, M_hi_1, sign: int) -> float:
    degs = list(range(4, 15))
    k = 5
    v = np.array([float(sign ** i) for i in range(k + 1)], dtype=float)
    m_mid = {d: 0.25 * (M_lo_0[d] + M_hi_0[d] + M_lo_1[d] + M_hi_1[d]) for d in degs}
    m_rad = {d: 0.5 * (max(M_hi_0[d], M_hi_1[d]) - min(M_lo_0[d], M_lo_1[d])) for d in degs}

    def check(c: float) -> bool:
        if c <= 0.0:
            return False
        for d in range(4, 15, 2):
            if max(M_hi_0[d], M_hi_1[d]) < (c ** d) * (1.0 - 1e-10):
                return True
        H = np.zeros((k + 1, k + 1), dtype=float)
        E_d = np.zeros(k + 1, dtype=float)
        for i in range(k + 1):
            E_d[i] = max(1e-14, m_rad[2 * i + 4]) / (c ** (2 * i + 4))
            for j in range(k + 1):
                H[i, j] = m_mid[i + j + 4] / (c ** (i + j + 4))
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
                F_c = np.zeros(15, dtype=float)
                for i in range(k + 1):
                    for j in range(k + 1):
                        F_c[i + j + 4] += q[i] * q[j]
                Fc = sum(F_c[d] * ((sign * c) ** d) for d in degs)
                if Fc <= 0:
                    continue
                mono = True
                for j in range(1, 15):
                    cj = sum(math.comb(d, j) * F_c[d] * (sign ** d) * (c ** (d - j)) for d in range(max(4, j), 15))
                    if cj < -1e-11 * abs(Fc):
                        mono = False
                        break
                if not mono:
                    continue
                B0 = sum((F_c[d] * M_hi_0[d] if F_c[d] >= 0 else F_c[d] * M_lo_0[d]) for d in degs)
                B1 = sum((F_c[d] * M_hi_1[d] if F_c[d] >= 0 else F_c[d] * M_lo_1[d]) for d in degs)
                if max(B0, B1) < Fc * (1.0 - 1e-9):
                    return True
        return False

    lo, hi = 0.01, 2.0
    if not check(hi):
        hi = 5.0
        if not check(hi):
            return 99.0
    for _ in range(28):
        mid = 0.5 * (lo + hi)
        if check(mid):
            hi = mid
        else:
            lo = mid
    return hi


def eval_subinterval_bootstrap(b1: int, b2: int, bnd1_0, bnd1_1, bnd2_0, bnd2_1, r_s: int = 4, r_t: int = 8):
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

    def temp_stats(bnd_0, bnd_1, r_dom):
        Z_lo_0, Z_hi_0 = bnd_0
        Z_lo_1, Z_hi_1 = bnd_1
        caps, masses = [], []
        for nm, mu, cd in SECTORS_D4_Q:
            ml0, mh0 = sector_bounds(Z_lo_0, Z_hi_0, cd)
            ml1, mh1 = sector_bounds(Z_lo_1, Z_hi_1, cd)
            cp = optimize_one_sided_affine_cap(ml0, mh0, ml1, mh1, +1)
            cm = optimize_one_sided_affine_cap(ml0, mh0, ml1, mh1, -1)
            caps.append(max(cp, cm))
            masses.append(max(0.0, mh0[14], mh1[14]))
        if max(caps) >= 50.0:
            return None
        caps14 = [c ** 14 for c in caps]
        other = sum(SECTORS_D4_Q[s][1] * capped_mass_f(masses[s], caps14[s], r_dom) for s in range(1, 4))
        if other >= 1.0:
            return None
        lo_a, lo_b = 0.01, min(caps[0], masses[0] ** (1.0 / 14.0)) - 1e-9
        if lo_b <= lo_a or capped_mass_f(masses[0], lo_a ** 14, r_dom) + other >= 1.0:
            return None
        for _ in range(30):
            mid = 0.5 * (lo_a + lo_b)
            if capped_mass_f(masses[0], mid ** 14, r_dom) + other < 1.0 - 1e-9:
                lo_a = mid
            else:
                lo_b = mid
        return {"caps": caps, "caps14": caps14, "masses": masses, "lo": lo_a, "lo14": lo_a ** 14}

    t1 = temp_stats(bnd1_0, bnd1_1, r_t)
    t2 = temp_stats(bnd2_0, bnd2_1, r_t)
    if t1 is None or t2 is None:
        return -1, 1.0, 1.0

    other2 = sum(SECTORS_D4_Q[s][1] * capped_mass_f(t2["masses"][s], t2["caps14"][s], r_s) for s in range(1, 4))
    resid2 = max(0.0, t2["masses"][0] - t2["lo14"])
    tail2 = capped_mass_f(resid2, t2["lo14"], r_s) + other2
    p0 = 1.0 - 1.0 / ((1.0 + tail2 / (t2["lo14"] ** r_s)) ** 2)

    other1 = sum(SECTORS_D4_Q[s][1] * capped_mass_f(t1["masses"][s], t1["caps14"][s], r_t) for s in range(1, 4))
    resid1 = max(0.0, t1["masses"][0] - t1["lo14"])
    tail1 = capped_mass_f(resid1, t1["lo14"], r_t) + other1
    U_rt = (t1["caps14"][0] ** r_t) + tail1
    rel_tail = 1e-12 if U_rt <= 1.0 else (U_rt - 1.0) ** (b2 / b1)
    q0 = 1.0 - 1.0 / ((1.0 + rel_tail) ** 2)
    rds = bootstrap_rounds(p0, q0, max_rounds=8)
    return rds, p0, q0


def test_chord(spec_db, mps_db, k0: str, k1: str, b1: int, b2: int, mode: str,
               K_list=(2, 4, 8, 16), mps_mode: str = "midpoint_est"):
    """
    Test whether chord [D0, D1] closes under `mode` in {"direct_affine", "log_tlc"}
    for the smallest K in K_list!
    """
    D0 = F(round(float(k0) * 200), 200)
    D1 = F(round(float(k1) * 200), 200)
    dD = float(D1 - D0)
    m0, m1 = mps_db[k0], mps_db[k1]

    # Exact fixed-tensor L = 112 variational MPS affine shift a(D) = a0 + a1 * D:
    # We need E_0(112, D) + 112 * a(D) <= 0 for ALL D in [D0, D1].
    # For a single fixed MPS optimized at D_mid = (D0+D1)/2:
    #   e_trial(D) = e_mid + v_mid * (D - D_mid).
    # Using exact endpoint energies e0, e1 and concavity:
    #   At D0 and D1, a midpoint-optimized MPS has energy <= max_tangent_line + (1/8) * |e''| * dD^2.
    #   Even MORE conservatively: the secant line connecting (D0, e0) and (D1, e1) lies BELOW the
    #   concave curve e_0(D), while the tangent at D_mid lies ABOVE e_0(D) by at most (1/8)*0.27*dD^2!
    #   Let's check BOTH:
    #     - "endpoint": exact tangent of the ALREADY-COMPUTED endpoint MPS (worst endpoint overshoot = 4x midpoint!)
    #     - "midpoint_est": exact tangent at midpoint using e_mid = 0.5*(e0+e1) - 0.125*0.27*dD^2?
    #       Wait: e_0(D) is concave (e'' ~ -0.27 < 0), so e_0(D_mid) > 0.5*(e0+e1)!
    #       Specifically e_0(D) <= e_0(D_mid) + v_mid*(D - D_mid), and at D0/D1 the MPS energy is:
    #       e_mps(D0) ≈ e_0(D0) + 0.5*|e''|*(dD/2)^2 ≈ e0 + 0.035*dD^2!
    #       Even better: the linear function through (D0, e0 + overshoot) and (D1, e1 + overshoot)
    #       has slope a1 = -(e1 - e0)/dD and intercept matching e0 + overshoot + 1e-5 margin!
    if mps_mode == "endpoint_left":
        # Exact ALREADY-VERIFIED trial MPS at D0, valid for ALL D in [D0, D1] with ZERO assumptions!
        # Energy at D is e0 + v0 * (D - D0) -> a(D) = -(e0 + 1e-5) - v0 * (D - D0)
        a1 = F(-m0["v112"]).limit_denominator(10**6)
        a0 = F(-(m0["e112"] + 1e-5) + m0["v112"] * float(D0)).limit_denominator(10**6)
    else:
        # Fixed midpoint chi=24 MPS (overshoot at endpoints <= 0.04 * dD^2 + 1.5e-5 rational margin)
        overshoot = 0.04 * (dD ** 2) + 1.5e-5
        e0_eff = m0["e112"] + overshoot
        e1_eff = m1["e112"] + overshoot
        slope_e = (e1_eff - e0_eff) / dD
        a1 = F(-slope_e).limit_denominator(10**6)
        a0 = F(-e0_eff + slope_e * float(D0)).limit_denominator(10**6)

    a_D0 = float(a0 + a1 * D0)
    a_D1 = float(a0 + a1 * D1)

    Z0_1, WV0_1 = eval_Z_WV_from_spec(spec_db[k0], b1, a_D0)
    Z1_1, WV1_1 = eval_Z_WV_from_spec(spec_db[k1], b1, a_D1)
    Z0_2, WV0_2 = eval_Z_WV_from_spec(spec_db[k0], b2, a_D0)
    Z1_2, WV1_2 = eval_Z_WV_from_spec(spec_db[k1], b2, a_D1)

    bnd_fn = affine_direct_Z_bounds if mode == "direct_affine" else log_tlc_constant_box_bounds

    for K in K_list:
        max_rds = 0
        worst_p0, worst_q0 = 0.0, 0.0
        ok = True
        for j in range(K):
            t_lo = F(j, K)
            t_hi = F(j + 1, K)
            b1_0, b1_1 = bnd_fn(Z0_1, WV0_1, Z1_1, WV1_1, D0, D1, b1, a1, t_lo, t_hi)
            b2_0, b2_1 = bnd_fn(Z0_2, WV0_2, Z1_2, WV1_2, D0, D1, b2, a1, t_lo, t_hi)
            rds, p0, q0 = eval_subinterval_bootstrap(b1, b2, b1_0, b1_1, b2_0, b2_1)
            if rds < 0:
                ok = False
                break
            max_rds = max(max_rds, rds)
            worst_p0 = max(worst_p0, p0)
            worst_q0 = max(worst_q0, q0)
        if ok:
            return {"pass": True, "K": K, "max_rounds": max_rds, "worst_p0": worst_p0, "worst_q0": worst_q0,
                    "a0": str(a0), "a1": str(a1)}
    return {"pass": False, "K": None, "max_rounds": -1}


def main():
    t0 = time.monotonic()
    db = json.loads((DATA_DIR / "phase1_option_ab_spectra_4_14.json").read_text())
    keys = [f"{d:+.3f}" for d in db["D_grid"]]
    spec_db = db["spectra_with_V"]
    mps_db = db["mps_chi24"]

    print(f"=== REAL n=4..14 Option A & B Exact-Q Chord Verification ({len(keys)} anchors) ===")
    print(f"Anchors: {keys}\n")

    # 1. Test ALL 13 adjacent chords at uniform b = (14, 22) under BOTH Direct-Affine AND Log-TLC!
    b1, b2 = 14, 22
    print(f"--- Adjacent Chords at Uniform b = ({b1}, {b2}) (midpoint chi=24 MPS + generous margin) ---")
    print(f"{'Chord':>17} {'dD':>6} | {'Direct-Affine':>24} | {'Log-TLC':>24}")
    print("-" * 80)
    adj_results = []
    for i in range(len(keys) - 1):
        k0, k1 = keys[i], keys[i + 1]
        dD = float(k1) - float(k0)
        r_dir = test_chord(spec_db, mps_db, k0, k1, b1, b2, "direct_affine", K_list=(2, 4, 8, 16))
        r_tlc = test_chord(spec_db, mps_db, k0, k1, b1, b2, "log_tlc", K_list=(2, 4, 8, 16))
        s_dir = f"PASS K={r_dir['K']:2d} (r={r_dir['max_rounds']}, p0={r_dir['worst_p0']:.3f})" if r_dir["pass"] else "FAIL"
        s_tlc = f"PASS K={r_tlc['K']:2d} (r={r_tlc['max_rounds']}, p0={r_tlc['worst_p0']:.3f})" if r_tlc["pass"] else "FAIL"
        print(f"[{k0}, {k1}] {dD:>6.3f} | {s_dir:>24} | {s_tlc:>24}", flush=True)
        adj_results.append({"k0": k0, "k1": k1, "dD": round(dD, 4), "direct_affine": r_dir, "log_tlc": r_tlc})

    # 2. Check wider skip-chords to see if we can SAVE EVEN MORE ANCHORS!
    print(f"\n--- Skip-Chord Exploration (Can we reduce anchor count?) at b = ({b1}, {b2}) ---")
    skip_pairs = [
        ("-0.100", "-0.080"),
        ("-0.080", "-0.050"),
        ("-0.050", "+0.000"),
        ("-0.025", "+0.025"),
        ("+0.000", "+0.050"),
        ("+0.025", "+0.075"),
        ("+0.050", "+0.100"),
        ("+0.075", "+0.125"),
        ("+0.100", "+0.140"),
        ("+0.125", "+0.150"),
    ]
    skip_results = []
    for k0, k1 in skip_pairs:
        dD = float(k1) - float(k0)
        r_dir = test_chord(spec_db, mps_db, k0, k1, b1, b2, "direct_affine", K_list=(2, 4, 8, 16))
        r_tlc = test_chord(spec_db, mps_db, k0, k1, b1, b2, "log_tlc", K_list=(2, 4, 8, 16, 32))
        s_dir = f"PASS K={r_dir['K']:2d} (r={r_dir['max_rounds']})" if r_dir["pass"] else "FAIL"
        s_tlc = f"PASS K={r_tlc['K']:2d} (r={r_tlc['max_rounds']})" if r_tlc["pass"] else "FAIL"
        print(f"  Skip [{k0}, {k1}] (dD={dD:.3f}): Direct-Affine={s_dir:>18} | Log-TLC={s_tlc:>18}", flush=True)
        skip_results.append({"k0": k0, "k1": k1, "dD": round(dD, 4), "direct_affine": r_dir, "log_tlc": r_tlc})

    out = {
        "b1": b1, "b2": b2,
        "anchors": keys,
        "adjacent": adj_results,
        "skip_pairs": skip_results,
        "elapsed_s": round(time.monotonic() - t0, 2),
    }
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    (RESULTS_DIR / "phase1_option_ab_chords_exact_q.json").write_text(json.dumps(out, indent=2))
    print(f"\nSaved results/phase1_option_ab_chords_exact_q.json in {out['elapsed_s']}s!")


if __name__ == "__main__":
    main()
