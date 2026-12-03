#!/usr/bin/env python3
"""
Exact Rational Macro-Band Filter Certificate Synthesizer & Pure-Kernel Lean 4 Emitter.

Converts raw 128-bit GPU Chebyshev trace/V-trace enclosures (W1, WV1, W2, WV2) and
pure-kernel variational MPS chord certificates (data/mps_chord_certs_all32.json) into:
  - lean/HaldaneMacroBand/AnchorData.lean   (ONE canonical AnchorTable & hypothesis per unique anchor)
  - lean/HaldaneMacroBand/Chords/Chord_XX.lean (decide +kernel sub-chord & shift-rescale proofs,
      wired directly to HaldaneMacroBand.MPSCerts.Chord_XX.variational_bound — ZERO external
      variational oracle!)
  - lean/HaldaneMacroBand/MacroBandTheorem.lean (nested unbroken continuous-band theorems)
  - lean/HaldaneMacroBand.lean

Supports `--check` mode (100% pure Python stdlib, ZERO NumPy required):
  - Re-verifies every raw GPU enclosure via exact fail-closed Cauchy-Schwarz Fraction arithmetic,
  - Re-verifies every shift-rescaling certificate (`checkShiftRescale`) in exact Fraction arithmetic,
  - Re-verifies every sub-chord D4 filter + 4/5-round bootstrap (`checkSubChordD4` / `_5`) in exact
    Fraction arithmetic,
  - Asserts bit-exact match against all emitted Lean 4 files on disk!

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
import time
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
RESULTS_DIR = ROOT / "results"
LEAN_DIR = ROOT / "lean" / "HaldaneMacroBand"

# Seam order matching D4IntervalFilter.lean `seamMat`: 0 = I, 1 = Rz, 2 = Rx, 3 = R4
SEAM_ORDER = ("I", "Rz", "Rx", "R4")
D4_WEIGHTS = (
    (F(1, 8), F(1, 8), F(1, 2), F(1, 4)),   # 0: A1 (mult 1)
    (F(1, 8), F(1, 8), F(0),    F(-1, 4)),  # 1: B  (mult 2)
    (F(1, 8), F(1, 8), F(-1, 2), F(1, 4)),  # 2: A2 (mult 1)
    (F(1, 4), F(-1, 4), F(0),   F(0)),      # 3: E  (mult 2)
)

GRID_TBL = 10**9


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def ceil_grid(x: F, den: int) -> F:
    num = (x.numerator * den + x.denominator - 1) // x.denominator
    return F(num, den)


def floor_grid(x: F, den: int) -> F:
    num = (x.numerator * den) // x.denominator
    return F(num, den)


def q_to_str(x: F) -> str:
    return f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)


def str_to_q(s: str) -> F:
    if "/" in s:
        a, b = s.split("/", 1)
        return F(int(a), int(b))
    return F(int(s), 1)


def exp_bounds_exact(x: F) -> tuple[F, F]:
    """Exact range-reduced rational bracket [lo, hi] for exp(x), valid for all x >= 0."""
    require(x >= 0, f"exp_bounds_exact expects x >= 0, got {x}")
    m = 0
    xr = x
    while xr > 1:
        xr /= 2
        m += 1
    term = total = F(1)
    for j in range(1, 61):
        term *= xr / j
        total += term
    tail = term * xr / 61 / (1 - xr / 62)
    lo_r, hi_r = total, total + tail
    for _ in range(m):
        lo_r *= lo_r
        hi_r *= hi_r
    return lo_r, hi_r


def enclose_gpu_entry_exact(entry: dict, b: int, a_shift: F) -> tuple[F, F, F, F]:
    """
    Exact fail-closed Cauchy-Schwarz squared-norm enclosure for BOTH:
      Z  in [z_lo, z_hi]
      WV in [v_lo, v_hi]
    matching scripts/12_preflight_c2_arb_and_parity.py (192/192 60-digit Arb verified).
    """
    n = int(entry["n"])
    seam = str(entry["seam"])
    S_H = int(entry["S_H"])
    E_num = int(entry["E_num"])
    K = int(entry["K"])
    Q_bits = int(entry["Q_bits"])
    if b == int(entry["b1"]):
        W_int = int(entry["W1"])
        WV_int = int(entry["WV1"])
        trunc_ub = str_to_q(str(entry["trunc1_str"]))
    elif b == int(entry["b2"]):
        W_int = int(entry["W2"])
        WV_int = int(entry["WV2"])
        trunc_ub = str_to_q(str(entry["trunc2_str"]))
    else:
        raise RuntimeError(f"Requested b={b} not in entry ({entry['b1']}, {entry['b2']})")

    Q = 1 << Q_bits
    dim = 3 ** n
    comp_fac = 2 if seam == "R4" else 1
    s_dim = math.isqrt(comp_fac * dim)
    if s_dim * s_dim < comp_fac * dim:
        s_dim += 1
    delta_max = trunc_ub + F(K + 1, 1 << 64) + F((K * (K + 1) // 2 + (K + 1)) * s_dim, Q)

    sw_dim = math.isqrt(dim * W_int)
    if sw_dim * sw_dim < dim * W_int:
        sw_dim += 1
    E_sq = F(2 * sw_dim, Q) * delta_max + F(dim) * (delta_max ** 2)

    E_shift = F(E_num, S_H)
    exp_arg = F(b * n) * (E_shift - a_shift)
    if exp_arg >= 0:
        sc_lo, sc_hi = exp_bounds_exact(exp_arg)
    else:
        r_lo, r_hi = exp_bounds_exact(-exp_arg)
        sc_lo, sc_hi = F(1) / r_hi, F(1) / r_lo

    Q2 = Q * Q
    W_q = F(W_int, Q2)
    WV_q = F(WV_int, Q2)

    z_lo = max(F(0), floor_grid(max(F(0), W_q - E_sq) * sc_lo, GRID_TBL))
    z_hi = ceil_grid((W_q + E_sq) * sc_hi, GRID_TBL)
    v_lo = max(F(0), floor_grid(max(F(0), WV_q - F(n) * E_sq) * sc_lo, GRID_TBL))
    v_hi = ceil_grid((WV_q + F(n) * E_sq) * sc_hi, GRID_TBL)
    require(0 <= z_lo <= z_hi and 0 <= v_lo <= v_hi, f"Invalid enclosure at n={n}, seam={seam}")
    return (z_lo, z_hi, v_lo, v_hi)


def build_anchor_table_from_gpu(entries_by_ns: dict, b: int, a_shift: F) -> list[list[tuple[F, F, F, F]]]:
    tbl = []
    for n in range(4, 15):
        row = []
        for s in SEAM_ORDER:
            e = entries_by_ns[(n, s)]
            row.append(enclose_gpu_entry_exact(e, b, a_shift))
        tbl.append(row)
    return tbl


def exp_taylor5_q(x: F) -> F:
    return F(1) + x + (x ** 2) / 2 + (x ** 3) / 6 + (x ** 4) / 24 + (x ** 5) / 120


def exp_taylor5_err_q(x: F) -> F:
    return (abs(x) ** 6) * F(7, 4320)


def rescale_anchor_table_taylor5(a_src: F, a_tgt: F, b: int, tbl_src) -> list[list[tuple[F, F, F, F]]]:
    """Build outward-rounded target AnchorTable guaranteed to pass AnchorShiftBridge.checkShiftRescale."""
    tbl_tgt = []
    for i in range(11):
        n = i + 4
        x = -(F(b * n) * (a_tgt - a_src))
        require(abs(x) <= 1, f"Shift rescale |x|={float(abs(x))} > 1 at n={n}, b={b}")
        loE = exp_taylor5_q(x) - exp_taylor5_err_q(x)
        hiE = exp_taylor5_q(x) + exp_taylor5_err_q(x)
        require(loE >= 0, f"Non-positive loE at n={n}, b={b}")
        row = []
        for g in range(4):
            z0, z1, v0, v1 = tbl_src[i][g]
            row.append((
                max(F(0), floor_grid(loE * z0, GRID_TBL)),
                ceil_grid(hiE * z1, GRID_TBL),
                max(F(0), floor_grid(loE * v0, GRID_TBL)),
                ceil_grid(hiE * v1, GRID_TBL),
            ))
        tbl_tgt.append(row)
    return tbl_tgt


def check_shift_rescale_exact(a_src: F, a_tgt: F, b: int, tbl_src, tbl_tgt) -> bool:
    """Exact replica of AnchorShiftBridge.checkShiftRescale."""
    for i in range(11):
        n = i + 4
        x = -(F(b * n) * (a_tgt - a_src))
        loE = exp_taylor5_q(x) - exp_taylor5_err_q(x)
        hiE = exp_taylor5_q(x) + exp_taylor5_err_q(x)
        if not (abs(x) <= 1 and loE >= 0):
            return False
        for g in range(4):
            sz0, sz1, sv0, sv1 = tbl_src[i][g]
            tz0, tz1, tv0, tv1 = tbl_tgt[i][g]
            if not (sz0 >= 0 and sv0 >= 0 and
                    tz0 <= loE * sz0 and hiE * sz1 <= tz1 and
                    tv0 <= loE * sv0 and hiE * sv1 <= tv1):
                return False
    return True


# ---------------------------------------------------------------------------
# Exact replicas of D4IntervalFilter.lean checkers (100% pure Python stdlib!)
# ---------------------------------------------------------------------------

def capped_mass_q(m: F, h: F, r: int) -> F:
    if h <= 0 or m <= 0:
        return F(0)
    q = m.numerator * h.denominator // (m.denominator * h.numerator)
    rem = m - q * h
    return q * (h ** r) + (rem ** r)


def fQ(u: F) -> F:
    return (u * u) / (2 * (1 - u) * (1 - u))


def filter_poly14(q: list[int]) -> list[int]:
    c = [0] * 15
    for i, qi in enumerate(q):
        for j, qj in enumerate(q):
            c[i + j + 4] += qi * qj
    return c


def shifted_filter14_int(coeffs: list[int], sign: int, p: int, qd: int, j: int) -> int:
    tot = 0
    for d in range(j, 15):
        tot += coeffs[d] * (sign ** d) * math.comb(d, j) * (p ** (d - j)) * (qd ** (14 - d))
    return tot


def affine_entry_bounds_q(D0: F, D1: F, a1: F, tLo: F, tHi: F, b: int, n: int,
                          e0: tuple[F, F, F, F], e1: tuple[F, F, F, F], side: int):
    z0_lo, z0_hi, v0_lo, v0_hi = e0
    z1_lo, z1_hi, v1_lo, v1_hi = e1
    dD = D1 - D0
    u0 = (1 - tLo) * z0_hi + tLo * z1_hi
    u1 = (1 - tHi) * z0_hi + tHi * z1_hi
    if side == 0:
        c0 = 1 - tLo * b * dD * a1 * n
        c1 = 1 - tHi * b * dD * a1 * n
        if c0 >= 0 and c1 >= 0:
            l0 = c0 * z0_lo - tLo * b * dD * v0_hi
            l1 = c1 * z0_lo - tHi * b * dD * v0_hi
        else:
            l0 = l1 = F(0)
    elif side == 1:
        c0 = 1 + (1 - tLo) * b * dD * a1 * n
        c1 = 1 + (1 - tHi) * b * dD * a1 * n
        if c0 >= 0 and c1 >= 0:
            l0 = c0 * z1_lo + (1 - tLo) * b * dD * v1_lo
            l1 = c1 * z1_lo + (1 - tHi) * b * dD * v1_lo
        elif c0 <= 0 and c1 <= 0:
            l0 = c0 * z1_hi + (1 - tLo) * b * dD * v1_lo
            l1 = c1 * z1_hi + (1 - tHi) * b * dD * v1_lo
        else:
            cmin = min(F(0), c0, c1)
            err = cmin * (z1_hi - z1_lo)
            l0 = c0 * z1_lo + err + (1 - tLo) * b * dD * v1_lo
            l1 = c1 * z1_lo + err + (1 - tHi) * b * dD * v1_lo
    else:
        l0 = l1 = F(0)
    return (l0, u0), (l1, u1)


def sector_affine_bounds_q(D0: F, D1: F, a1: F, tLo: F, tHi: F, b: int, tbl0, tbl1, sides, sec: int, d: int):
    ml0 = mh0 = ml1 = mh1 = F(0)
    for g in range(4):
        w = D4_WEIGHTS[sec][g]
        if w == 0:
            continue
        (l0, u0), (l1, u1) = affine_entry_bounds_q(D0, D1, a1, tLo, tHi, b, d, tbl0[d - 4][g], tbl1[d - 4][g], sides[d - 4][g])
        if w >= 0:
            ml0 += w * l0; mh0 += w * u0; ml1 += w * l1; mh1 += w * u1
        else:
            ml0 += w * u0; mh0 += w * l0; ml1 += w * u1; mh1 += w * l1
    return (ml0, mh0), (ml1, mh1)


def check_ray14_exact(D0: F, D1: F, a1: F, tLo: F, tHi: F, b: int, tbl0, tbl1, sides, sec: int,
                      sign: int, cap: F, q_int: list[int]) -> bool:
    if cap <= 0 or sign not in (1, -1) or len(q_int) > 6:
        return False
    coeffs = filter_poly14(q_int)
    B0 = B1 = F(0)
    for d in range(4, 15):
        c = coeffs[d]
        if c == 0:
            continue
        (ml0, mh0), (ml1, mh1) = sector_affine_bounds_q(D0, D1, a1, tLo, tHi, b, tbl0, tbl1, sides, sec, d)
        if c >= 0:
            B0 += c * mh0; B1 += c * mh1
        else:
            B0 += c * ml0; B1 += c * ml1
    p, qd = cap.numerator, cap.denominator
    c0 = shifted_filter14_int(coeffs, sign, p, qd, 0)
    if not (B0.numerator * (qd ** 14) < c0 * B0.denominator):
        return False
    if not (B1.numerator * (qd ** 14) < c0 * B1.denominator):
        return False
    for j in range(1, 15):
        if shifted_filter14_int(coeffs, sign, p, qd, j) < 0:
            return False
    return True


def check_subchord_exact(tbl0_14, tbl1_14, tbl0_22, tbl1_22, c: dict) -> bool:
    """Exact replica of D4IntervalFilter.checkSubChordD4 (4 rounds) or checkSubChordD4_5 (5 rounds)."""
    D0, D1, a0, a1, tLo, tHi = c["D0"], c["D1"], c["a0"], c["a1"], c["tLo"], c["tHi"]
    if not (D0 < D1 and 0 <= tLo and tLo < tHi and tHi <= 1):
        return False
    for b, tbl0, tbl1, sides, rays, lo, lo_lo, lo_hi, caps in (
        (14, tbl0_14, tbl1_14, c["sides14"], c["rays14"], c["lo14"], c["lo14_14_lo"], c["lo14_14_hi"], c["cap14_14"]),
        (22, tbl0_22, tbl1_22, c["sides22"], c["rays22"], c["lo22"], c["lo22_14_lo"], c["lo22_14_hi"], c["cap22_14"]),
    ):
        if len(rays) != 8:
            return False
        for s in range(4):
            sg_p, cap_p, qp = rays[2 * s]
            sg_m, cap_m, qm = rays[2 * s + 1]
            if sg_p != 1 or sg_m != -1:
                return False
            if not check_ray14_exact(D0, D1, a1, tLo, tHi, b, tbl0, tbl1, sides, s, 1, cap_p, qp):
                return False
            if not check_ray14_exact(D0, D1, a1, tLo, tHi, b, tbl0, tbl1, sides, s, -1, cap_m, qm):
                return False
            if not (max(cap_p, cap_m) ** 14 <= caps[s]):
                return False
        if not (lo > 0 and lo_lo > 0 and lo_hi > 0 and lo_lo <= lo ** 14 <= lo_hi):
            return False
        if not (caps[1] > 0 and caps[2] > 0 and caps[3] > 0):
            return False

    def mass14(b, tbl0, tbl1, sides, sec):
        (_, mh0), (_, mh1) = sector_affine_bounds_q(D0, D1, a1, tLo, tHi, b, tbl0, tbl1, sides, sec, 14)
        return max(mh0, mh1)

    m14 = [mass14(14, tbl0_14, tbl1_14, c["sides14"], s) for s in range(4)]
    m22 = [mass14(22, tbl0_22, tbl1_22, c["sides22"], s) for s in range(4)]
    caps14 = c["cap14_14"]
    caps22 = c["cap22_14"]
    o14_8 = 2 * capped_mass_q(m14[1], caps14[1], 8) + capped_mass_q(m14[2], caps14[2], 8) + 2 * capped_mass_q(m14[3], caps14[3], 8)
    o22_8 = 2 * capped_mass_q(m22[1], caps22[1], 8) + capped_mass_q(m22[2], caps22[2], 8) + 2 * capped_mass_q(m22[3], caps22[3], 8)
    o22_4 = 2 * capped_mass_q(m22[1], caps22[1], 4) + capped_mass_q(m22[2], caps22[2], 4) + 2 * capped_mass_q(m22[3], caps22[3], 4)
    tail14_112 = (m14[0] - c["lo14_14_lo"]) ** 8 + o14_8
    tail22_56 = (m22[0] - c["lo22_14_lo"]) ** 4 + o22_4

    rounds = c["rounds"]
    p0, q0 = rounds[0]
    if not (capped_mass_q(m14[0], c["lo14_14_hi"], 8) + o14_8 < 1 and c["lo14_14_lo"] <= m14[0]):
        return False
    if not (capped_mass_q(m22[0], c["lo22_14_hi"], 8) + o22_8 < 1 and c["lo22_14_lo"] <= m22[0]):
        return False
    if not (caps14[0] ** 8 + tail14_112 <= c["u112_ceil"] and c["u112_ceil"] > 1 and c["relTail"] >= 0):
        return False
    if not ((c["u112_ceil"] - 1) ** 11 <= c["relTail"] ** 7):
        return False
    if not (1 - (1 + tail22_56 / (c["lo22_14_lo"] ** 4)) ** (-2) <= p0):
        return False
    if not (1 - (1 + c["relTail"]) ** (-2) <= q0):
        return False
    if not (tail22_56 >= 0 and m14[1] >= 0 and m14[2] >= 0 and m14[3] >= 0 and m22[1] >= 0 and m22[2] >= 0 and m22[3] >= 0):
        return False

    n_rounds = int(c["n_rounds"])
    if n_rounds not in (4, 5) or len(rounds) != n_rounds + 1:
        return False
    for r in range(n_rounds):
        p_cur, q_cur = rounds[r]
        p_nxt, q_nxt = rounds[r + 1]
        if not (0 <= p_cur < 1 and 0 <= q_cur < 1):
            return False
        u1 = 1 - (1 - p_cur) ** 2 * (1 - q_cur)
        if not (0 <= u1 < 1 and fQ(u1) <= p_nxt and 0 <= p_nxt < 1):
            return False
        u2 = 1 - (1 - q_cur) ** 2 * (1 - p_nxt)
        if not (0 <= u2 < 1 and fQ(u2) <= q_nxt and 0 <= q_nxt < 1):
            return False
    pf, qf = rounds[-1]
    return pf <= F(1, 100) and qf <= F(1, 100)


# ---------------------------------------------------------------------------
# Synthesis (only invoked without --check; uses NumPy linear solve for ray q)
# ---------------------------------------------------------------------------

def choose_sides(D0: F, D1: F, a1: F, tLo: F, tHi: F, b: int, tbl0, tbl1):
    sides = []
    for n in range(4, 15):
        row = []
        for g in range(4):
            e0 = tbl0[n - 4][g]
            e1 = tbl1[n - 4][g]
            best_s, best_key = 2, (True, F(0))
            for s in (0, 1, 2):
                (l0, _), (l1, _) = affine_entry_bounds_q(D0, D1, a1, tLo, tHi, b, n, e0, e1, s)
                key = (min(l0, l1) >= 0, l0 + l1)
                if key > best_key:
                    best_key = key
                    best_s = s
            row.append(best_s)
        sides.append(row)
    return sides


def synthesize_ray_exact(D0: F, D1: F, a1: F, tLo: F, tHi: F, b: int, tbl0, tbl1, sides, sec: int, sign: int):
    import numpy as np
    M_lo_0, M_hi_0, M_lo_1, M_hi_1 = {}, {}, {}, {}
    for d in range(4, 15):
        (ml0, mh0), (ml1, mh1) = sector_affine_bounds_q(D0, D1, a1, tLo, tHi, b, tbl0, tbl1, sides, sec, d)
        M_lo_0[d], M_hi_0[d] = float(ml0), float(mh0)
        M_lo_1[d], M_hi_1[d] = float(ml1), float(mh1)
    degs = list(range(4, 15))
    k = 5
    v = np.array([float(sign ** i) for i in range(k + 1)], dtype=float)
    m_mid = {d: 0.25 * (M_lo_0[d] + M_hi_0[d] + M_lo_1[d] + M_hi_1[d]) for d in degs}
    m_rad = {d: 0.5 * (max(M_hi_0[d], M_hi_1[d]) - min(M_lo_0[d], M_lo_1[d])) for d in degs}

    def find_q_for_cap(c_f: float):
        cap_q = ceil_grid(F(c_f).limit_denominator(10**7), 10**6)
        for i in range(k + 1):
            q_triv = [1 if idx == i else 0 for idx in range(k + 1)]
            if check_ray14_exact(D0, D1, a1, tLo, tHi, b, tbl0, tbl1, sides, sec, sign, cap_q, q_triv):
                return cap_q, q_triv
        c = float(cap_q)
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
                q_real = np.array([q_u[i] / (c ** i) for i in range(k + 1)], dtype=float)
                mx = float(np.max(np.abs(q_real)))
                if mx <= 0 or not np.isfinite(mx):
                    continue
                for int_scale in (10**4, 10**5, 10**6):
                    q_int = [int(round(val / mx * int_scale)) for val in q_real]
                    if check_ray14_exact(D0, D1, a1, tLo, tHi, b, tbl0, tbl1, sides, sec, sign, cap_q, q_int):
                        return cap_q, q_int
        return None

    lo, hi = 0.01, 2.0
    best = find_q_for_cap(hi)
    if best is None:
        hi = 5.0
        best = find_q_for_cap(hi)
        if best is None:
            return None
    for _ in range(22):
        mid = 0.5 * (lo + hi)
        cand = find_q_for_cap(mid)
        if cand is not None:
            hi = mid
            best = cand
        else:
            lo = mid
    for bump in (0.0, 2e-4, 5e-4):
        cand = find_q_for_cap(hi + bump)
        if cand is not None:
            best = cand
            break
    return sign, best[0], best[1]


def try_synthesize_subchord(D0: F, D1: F, a0: F, a1: F, tLo: F, tHi: F,
                            tbl0_14, tbl1_14, tbl0_22, tbl1_22, max_rounds: int = 4) -> dict | None:
    sides14 = choose_sides(D0, D1, a1, tLo, tHi, 14, tbl0_14, tbl1_14)
    sides22 = choose_sides(D0, D1, a1, tLo, tHi, 22, tbl0_22, tbl1_22)

    rays14, rays22 = [], []
    for sec in range(4):
        for sg in (+1, -1):
            r14 = synthesize_ray_exact(D0, D1, a1, tLo, tHi, 14, tbl0_14, tbl1_14, sides14, sec, sg)
            r22 = synthesize_ray_exact(D0, D1, a1, tLo, tHi, 22, tbl0_22, tbl1_22, sides22, sec, sg)
            if r14 is None or r22 is None:
                return None
            rays14.append(r14)
            rays22.append(r22)

    def get_masses(b, tbl0, tbl1, sides):
        ms = []
        for sec in range(4):
            (_, mh0), (_, mh1) = sector_affine_bounds_q(D0, D1, a1, tLo, tHi, b, tbl0, tbl1, sides, sec, 14)
            ms.append(max(mh0, mh1))
        return ms

    m14 = get_masses(14, tbl0_14, tbl1_14, sides14)
    m22 = get_masses(22, tbl0_22, tbl1_22, sides22)
    caps14_14 = [ceil_grid(max(rays14[2 * s][1], rays14[2 * s + 1][1]) ** 14, 10**9) for s in range(4)]
    caps22_14 = [ceil_grid(max(rays22[2 * s][1], rays22[2 * s + 1][1]) ** 14, 10**9) for s in range(4)]

    def find_lo(ms, caps14):
        o8 = 2 * capped_mass_q(ms[1], caps14[1], 8) + capped_mass_q(ms[2], caps14[2], 8) + 2 * capped_mass_q(ms[3], caps14[3], 8)
        if o8 >= 1:
            return None
        lo_a, lo_b = 0.01, min(float(caps14[0]) ** (1 / 14), float(ms[0]) ** (1 / 14)) - 1e-7
        if lo_b <= lo_a:
            return None
        for _ in range(36):
            mid = 0.5 * (lo_a + lo_b)
            mid_q = floor_grid(F(mid).limit_denominator(10**8), 10**7)
            lo14_hi = ceil_grid(mid_q ** 14, 10**9)
            if capped_mass_q(ms[0], lo14_hi, 8) + o8 < 1:
                lo_a = mid
            else:
                lo_b = mid
        lo_q = floor_grid(F(lo_a).limit_denominator(10**8), 10**7)
        lo14_lo = floor_grid(lo_q ** 14, 10**9)
        lo14_hi = ceil_grid(lo_q ** 14, 10**9)
        if not (lo14_lo > 0 and lo14_lo <= lo_q ** 14 <= lo14_hi and capped_mass_q(ms[0], lo14_hi, 8) + o8 < 1 and lo14_lo <= ms[0]):
            return None
        return lo_q, lo14_lo, lo14_hi, o8

    f14 = find_lo(m14, caps14_14)
    f22 = find_lo(m22, caps22_14)
    if f14 is None or f22 is None:
        return None
    lo14, lo14_14_lo, lo14_14_hi, o14_8 = f14
    lo22, lo22_14_lo, lo22_14_hi, o22_8 = f22

    tail14_112 = (m14[0] - lo14_14_lo) ** 8 + o14_8
    u112_raw = caps14_14[0] ** 8 + tail14_112
    u112_ceil = max(F(10000001, 10000000), ceil_grid(u112_raw, 10**8))
    relTail_f = (float(u112_ceil - 1)) ** (11.0 / 7.0)
    relTail = ceil_grid(F(relTail_f).limit_denominator(10**9) + F(1, 10**8), 10**8)
    while (u112_ceil - 1) ** 11 > relTail ** 7:
        relTail += F(1, 10**8)

    o22_4 = 2 * capped_mass_q(m22[1], caps22_14[1], 4) + capped_mass_q(m22[2], caps22_14[2], 4) + 2 * capped_mass_q(m22[3], caps22_14[3], 4)
    tail22_56 = (m22[0] - lo22_14_lo) ** 4 + o22_4
    p0_raw = 1 - (1 + tail22_56 / (lo22_14_lo ** 4)) ** (-2)
    q0_raw = 1 - (1 + relTail) ** (-2)
    p0 = ceil_grid(p0_raw, 10**7)
    q0 = ceil_grid(q0_raw, 10**7)
    if not (0 <= p0 < 1 and 0 <= q0 < 1):
        return None

    p_cur, q_cur = p0, q0
    rounds = [(p0, q0)]
    for _ in range(max_rounds):
        u1 = 1 - (1 - p_cur) ** 2 * (1 - q_cur)
        if not (0 <= u1 < 1):
            return None
        p_nxt = ceil_grid(fQ(u1), 10**7)
        if not (0 <= p_nxt < 1):
            return None
        u2 = 1 - (1 - q_cur) ** 2 * (1 - p_nxt)
        if not (0 <= u2 < 1):
            return None
        q_nxt = ceil_grid(fQ(u2), 10**7)
        if not (0 <= q_nxt < 1):
            return None
        p_cur, q_cur = p_nxt, q_nxt
        rounds.append((p_cur, q_cur))

    if not (rounds[-1][0] <= F(1, 100) and rounds[-1][1] <= F(1, 100)):
        return None

    cert = {
        "D0": D0, "D1": D1, "a0": a0, "a1": a1, "tLo": tLo, "tHi": tHi,
        "sides14": sides14, "sides22": sides22,
        "rays14": rays14, "rays22": rays22,
        "lo14": lo14, "lo14_14_lo": lo14_14_lo, "lo14_14_hi": lo14_14_hi,
        "cap14_14": caps14_14, "u112_ceil": u112_ceil, "relTail": relTail,
        "lo22": lo22, "lo22_14_lo": lo22_14_lo, "lo22_14_hi": lo22_14_hi,
        "cap22_14": caps22_14, "rounds": rounds, "n_rounds": max_rounds,
    }
    if not check_subchord_exact(tbl0_14, tbl1_14, tbl0_22, tbl1_22, cert):
        return None
    return cert


def synthesize_chord_partition(D0: F, D1: F, a0: F, a1: F, tbl0_14, tbl1_14, tbl0_22, tbl1_22) -> tuple[int, list[dict]]:
    """Try 4 rounds (L>=896) at K=1,2,4 first; fallback to 5 rounds (L>=1792) at K=1,2,4,8."""
    for n_rounds in (4, 5):
        for K in (1, 2, 4, 8):
            subs = []
            ok = True
            for j in range(K):
                c = try_synthesize_subchord(
                    D0, D1, a0, a1, F(j, K), F(j + 1, K),
                    tbl0_14, tbl1_14, tbl0_22, tbl1_22, max_rounds=n_rounds,
                )
                if c is None:
                    ok = False
                    break
                subs.append(c)
            if ok:
                return n_rounds, subs
    raise RuntimeError(f"Failed to synthesize chord [{D0}, {D1}] up to K=8, 5 rounds!")


# ---------------------------------------------------------------------------
# Serialization / Deserialization & Lean 4 Formatting
# ---------------------------------------------------------------------------

def subchord_to_json(c: dict) -> dict:
    return {
        "D0": q_to_str(c["D0"]), "D1": q_to_str(c["D1"]),
        "a0": q_to_str(c["a0"]), "a1": q_to_str(c["a1"]),
        "tLo": q_to_str(c["tLo"]), "tHi": q_to_str(c["tHi"]),
        "sides14": c["sides14"], "sides22": c["sides22"],
        "rays14": [[sg, q_to_str(cap), qi] for sg, cap, qi in c["rays14"]],
        "rays22": [[sg, q_to_str(cap), qi] for sg, cap, qi in c["rays22"]],
        "lo14": q_to_str(c["lo14"]),
        "lo14_14_lo": q_to_str(c["lo14_14_lo"]),
        "lo14_14_hi": q_to_str(c["lo14_14_hi"]),
        "cap14_14": [q_to_str(x) for x in c["cap14_14"]],
        "u112_ceil": q_to_str(c["u112_ceil"]),
        "relTail": q_to_str(c["relTail"]),
        "lo22": q_to_str(c["lo22"]),
        "lo22_14_lo": q_to_str(c["lo22_14_lo"]),
        "lo22_14_hi": q_to_str(c["lo22_14_hi"]),
        "cap22_14": [q_to_str(x) for x in c["cap22_14"]],
        "rounds": [[q_to_str(p), q_to_str(q)] for p, q in c["rounds"]],
        "n_rounds": int(c["n_rounds"]),
    }


def subchord_from_json(d: dict) -> dict:
    return {
        "D0": str_to_q(d["D0"]), "D1": str_to_q(d["D1"]),
        "a0": str_to_q(d["a0"]), "a1": str_to_q(d["a1"]),
        "tLo": str_to_q(d["tLo"]), "tHi": str_to_q(d["tHi"]),
        "sides14": d["sides14"], "sides22": d["sides22"],
        "rays14": [(int(sg), str_to_q(cap), [int(v) for v in qi]) for sg, cap, qi in d["rays14"]],
        "rays22": [(int(sg), str_to_q(cap), [int(v) for v in qi]) for sg, cap, qi in d["rays22"]],
        "lo14": str_to_q(d["lo14"]),
        "lo14_14_lo": str_to_q(d["lo14_14_lo"]),
        "lo14_14_hi": str_to_q(d["lo14_14_hi"]),
        "cap14_14": [str_to_q(x) for x in d["cap14_14"]],
        "u112_ceil": str_to_q(d["u112_ceil"]),
        "relTail": str_to_q(d["relTail"]),
        "lo22": str_to_q(d["lo22"]),
        "lo22_14_lo": str_to_q(d["lo22_14_lo"]),
        "lo22_14_hi": str_to_q(d["lo22_14_hi"]),
        "cap22_14": [str_to_q(x) for x in d["cap22_14"]],
        "rounds": [(str_to_q(p), str_to_q(q)) for p, q in d["rounds"]],
        "n_rounds": int(d["n_rounds"]),
    }


def fmt_q(x: F) -> str:
    if x.denominator == 1:
        return f"({x.numerator} : ℚ)" if x.numerator < 0 else str(x.numerator)
    return f"({x.numerator} / {x.denominator})"


def fmt_r(x: F) -> str:
    if x.denominator == 1:
        return f"({x.numerator} : ℝ)"
    return f"(({x.numerator} : ℝ) / {x.denominator})"


def anchor_ident(D: F) -> str:
    # Deterministic clean Lean identifier from D in multiples of 1/400
    num400 = int(D * 400)
    require(F(num400, 400) == D, f"Anchor D={D} not a multiple of 1/400")
    sign = "m" if num400 < 0 else "p"
    return f"a_{sign}{abs(num400):03d}"


def fmt_table(tbl) -> str:
    rows = []
    for row in tbl:
        es = ", ".join(f"⟨{fmt_q(a)}, {fmt_q(b)}, {fmt_q(c)}, {fmt_q(d)}⟩" for a, b, c, d in row)
        rows.append(f"    [{es}]")
    return "[\n" + ",\n".join(rows) + "\n  ]"


def fmt_sides(st) -> str:
    return "[" + ", ".join("[" + ", ".join(str(x) for x in r) + "]" for r in st) + "]"


def fmt_rays(rays) -> str:
    items = []
    for sign, cap, q_int in rays:
        qs = "[" + ", ".join(str(v) for v in q_int) + "]"
        items.append(f"    ({sign}, {fmt_q(cap)}, {qs})")
    return "[\n" + ",\n".join(items) + "\n  ]"


def fmt_cert(name: str, c: dict) -> str:
    r = c["rounds"]
    return f"""def {name} : SubChordCert where
  D0 := {fmt_q(c['D0'])}
  D1 := {fmt_q(c['D1'])}
  a0 := {fmt_q(c['a0'])}
  a1 := {fmt_q(c['a1'])}
  tLo := {fmt_q(c['tLo'])}
  tHi := {fmt_q(c['tHi'])}
  sides14 := {fmt_sides(c['sides14'])}
  sides22 := {fmt_sides(c['sides22'])}
  rays14 := {fmt_rays(c['rays14'])}
  rays22 := {fmt_rays(c['rays22'])}
  lo14 := {fmt_q(c['lo14'])}
  lo14_14_lo := {fmt_q(c['lo14_14_lo'])}
  lo14_14_hi := {fmt_q(c['lo14_14_hi'])}
  cap14_14_0 := {fmt_q(c['cap14_14'][0])}
  cap14_14_1 := {fmt_q(c['cap14_14'][1])}
  cap14_14_2 := {fmt_q(c['cap14_14'][2])}
  cap14_14_3 := {fmt_q(c['cap14_14'][3])}
  u112_ceil := {fmt_q(c['u112_ceil'])}
  relTail := {fmt_q(c['relTail'])}
  lo22 := {fmt_q(c['lo22'])}
  lo22_14_lo := {fmt_q(c['lo22_14_lo'])}
  lo22_14_hi := {fmt_q(c['lo22_14_hi'])}
  cap22_14_0 := {fmt_q(c['cap22_14'][0])}
  cap22_14_1 := {fmt_q(c['cap22_14'][1])}
  cap22_14_2 := {fmt_q(c['cap22_14'][2])}
  cap22_14_3 := {fmt_q(c['cap22_14'][3])}
  p0 := {fmt_q(r[0][0])}
  q0 := {fmt_q(r[0][1])}
  p1 := {fmt_q(r[1][0])}
  q1 := {fmt_q(r[1][1])}
  p2 := {fmt_q(r[2][0])}
  q2 := {fmt_q(r[2][1])}
  p3 := {fmt_q(r[3][0])}
  q3 := {fmt_q(r[3][1])}
  p4 := {fmt_q(r[4][0])}
  q4 := {fmt_q(r[4][1])}
"""


def render_anchor_data_lean(canonical_anchors: list[dict]) -> str:
    lines = ["""import HaldaneMacroBand.D4IntervalFilter

/-!
# Canonical GPU Anchor Enclosures (`AnchorData`)

Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)
Auto-generated deterministically by `scripts/24_emit_macro_band_lean.py`.

Each unique GPU anchor `D_k` carries **exactly one** canonical rational enclosure table
pair (`tbl_14`, `tbl_22`) at its canonical shift `a_canon`, and **exactly one**
`AnchorEnclosed` field per temperature in `MacroBandEnclosures`.
-/

namespace HaldaneMacroBand.AnchorData

open HaldaneMacroBand.D4IntervalFilter
"""]
    for anc in canonical_anchors:
        aid = anc["ident"]
        D = anc["D"]
        a_can = anc["a_canon"]
        lines.append(f"def D_{aid} : ℚ := {fmt_q(D)}")
        lines.append(f"def aCanon_{aid} : ℚ := {fmt_q(a_can)}")
        lines.append(f"def tbl14_{aid} : AnchorTable := {fmt_table(anc['tbl14'])}")
        lines.append(f"def tbl22_{aid} : AnchorTable := {fmt_table(anc['tbl22'])}\n")

    lines.append("/-- Canonical anchor enclosure bundle: ONE `AnchorEnclosed` hypothesis per unique GPU anchor and temperature. -/")
    lines.append("structure MacroBandEnclosures where")
    for anc in canonical_anchors:
        aid = anc["ident"]
        lines.append(f"  enc14_{aid} : AnchorEnclosed D_{aid} aCanon_{aid} 14 tbl14_{aid}")
        lines.append(f"  enc22_{aid} : AnchorEnclosed D_{aid} aCanon_{aid} 22 tbl22_{aid}")
    lines.append("\nend HaldaneMacroBand.AnchorData\n")
    return "\n".join(lines)


def render_chord_lean(ch: dict, anc0: dict, anc1: dict) -> str:
    idx = ch["chord_idx"]
    D0, D1, a0, a1 = ch["D0"], ch["D1"], ch["a0"], ch["a1"]
    aD0 = a0 + a1 * D0
    aD1 = a0 + a1 * D1
    id0, id1 = anc0["ident"], anc1["ident"]
    n_rounds = int(ch["n_rounds"])
    subs = ch["subs"]
    K = len(subs)
    L_min = 896 if n_rounds == 4 else 1792
    gap_den = 352 if n_rounds == 4 else 704
    thm_suffix = "896" if n_rounds == 4 else "1792"

    need_rs0 = (aD0 != anc0["a_canon"])
    need_rs1 = (aD1 != anc1["a_canon"])

    lines = [f"""import Mathlib.Tactic
import HaldaneMacroBand.D4IntervalFilter
import HaldaneMacroBand.AnchorShiftBridge
import HaldaneMacroBand.AnchorData
import HaldaneMacroBand.MPSCerts.Chord_{idx:02d}

/-!
# Macro-Band Chord `{idx:02d}` (`D ∈ [{float(D0):+.4f}, {float(D1):+.4f}]`, `K = {K}` sub-chords, `L ≥ {L_min}`)

Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)
Auto-generated deterministically by `scripts/24_emit_macro_band_lean.py`.
Zero `sorry`, zero `native_decide`, zero external variational oracle!
-/

namespace HaldaneMacroBand.Chords.Chord_{idx:02d}

open Matrix PurityBootstrap.Spin1Hamiltonian
open HaldaneMacroBand.ConvexTLC HaldaneMacroBand.D4IntervalFilter
open HaldaneMacroBand.AnchorShiftBridge HaldaneMacroBand.AnchorData
"""]

    # Endpoint tables (direct canonical or Taylor-5 rescaled)
    if need_rs0:
        lines.append(f"def tbl0_14 : AnchorTable := {fmt_table(ch['tbl0_14'])}")
        lines.append(f"def tbl0_22 : AnchorTable := {fmt_table(ch['tbl0_22'])}")
        lines.append(f"private theorem rs0_14_ok : checkShiftRescale aCanon_{id0} ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D0)}) 14 tbl14_{id0} tbl0_14 = true := by decide +kernel")
        lines.append(f"private theorem rs0_22_ok : checkShiftRescale aCanon_{id0} ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D0)}) 22 tbl22_{id0} tbl0_22 = true := by decide +kernel")
    else:
        lines.append(f"abbrev tbl0_14 : AnchorTable := tbl14_{id0}")
        lines.append(f"abbrev tbl0_22 : AnchorTable := tbl22_{id0}")

    if need_rs1:
        lines.append(f"def tbl1_14 : AnchorTable := {fmt_table(ch['tbl1_14'])}")
        lines.append(f"def tbl1_22 : AnchorTable := {fmt_table(ch['tbl1_22'])}")
        lines.append(f"private theorem rs1_14_ok : checkShiftRescale aCanon_{id1} ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D1)}) 14 tbl14_{id1} tbl1_14 = true := by decide +kernel")
        lines.append(f"private theorem rs1_22_ok : checkShiftRescale aCanon_{id1} ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D1)}) 22 tbl22_{id1} tbl1_22 = true := by decide +kernel")
    else:
        lines.append(f"abbrev tbl1_14 : AnchorTable := tbl14_{id1}")
        lines.append(f"abbrev tbl1_22 : AnchorTable := tbl22_{id1}")

    lines.append("")
    for j, sc in enumerate(subs):
        lines.append(fmt_cert(f"sub{j}", sc))
        if n_rounds == 4:
            lines.append(f"private theorem sub{j}_valid : checkSubChordD4 tbl0_14 tbl1_14 tbl0_22 tbl1_22 sub{j} = true := by decide +kernel\n")
        else:
            p5, q5 = sc["rounds"][5]
            lines.append(f"def sub{j}_p5 : ℚ := {fmt_q(p5)}")
            lines.append(f"def sub{j}_q5 : ℚ := {fmt_q(q5)}")
            lines.append(f"private theorem sub{j}_valid : checkSubChordD4_5 tbl0_14 tbl1_14 tbl0_22 tbl1_22 sub{j} sub{j}_p5 sub{j}_q5 = true := by decide +kernel\n")

    # Master chord theorem using canonical MacroBandEnclosures + pure-kernel MPSCerts.Chord_XX
    lines.append(f"""theorem chord_gap_{thm_suffix} (enc : MacroBandEnclosures) :
    ∀ D : ℝ, ({fmt_q(D0)} : ℝ) ≤ D → D ≤ ({fmt_q(D1)} : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : {L_min} ≤ L,
        ∃ k₀ : Spin1Cfg L,
          (∀ k : Spin1Cfg L,
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
          (∀ k : Spin1Cfg L, k ≠ k₀ →
            Real.log 20 / {gap_den} <
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
                (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀) := by""")

    # Anchor proofs
    if need_rs0:
        lines.append(f"  have hE0_14 : AnchorEnclosed {fmt_q(D0)} ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D0)}) 14 tbl0_14 := anchorEnclosed_of_shift_rescale D_{id0} aCanon_{id0} _ 14 tbl14_{id0} tbl0_14 enc.enc14_{id0} rs0_14_ok")
        lines.append(f"  have hE0_22 : AnchorEnclosed {fmt_q(D0)} ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D0)}) 22 tbl0_22 := anchorEnclosed_of_shift_rescale D_{id0} aCanon_{id0} _ 22 tbl22_{id0} tbl0_22 enc.enc22_{id0} rs0_22_ok")
    else:
        lines.append(f"  have hE0_14 : AnchorEnclosed {fmt_q(D0)} ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D0)}) 14 tbl0_14 := by")
        lines.append(f"    have heq : ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D0)} : ℚ) = aCanon_{id0} := by norm_num [aCanon_{id0}]")
        lines.append(f"    rw [heq]; exact enc.enc14_{id0}")
        lines.append(f"  have hE0_22 : AnchorEnclosed {fmt_q(D0)} ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D0)}) 22 tbl0_22 := by")
        lines.append(f"    have heq : ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D0)} : ℚ) = aCanon_{id0} := by norm_num [aCanon_{id0}]")
        lines.append(f"    rw [heq]; exact enc.enc22_{id0}")

    if need_rs1:
        lines.append(f"  have hE1_14 : AnchorEnclosed {fmt_q(D1)} ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D1)}) 14 tbl1_14 := anchorEnclosed_of_shift_rescale D_{id1} aCanon_{id1} _ 14 tbl14_{id1} tbl1_14 enc.enc14_{id1} rs1_14_ok")
        lines.append(f"  have hE1_22 : AnchorEnclosed {fmt_q(D1)} ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D1)}) 22 tbl1_22 := anchorEnclosed_of_shift_rescale D_{id1} aCanon_{id1} _ 22 tbl22_{id1} tbl1_22 enc.enc22_{id1} rs1_22_ok")
    else:
        lines.append(f"  have hE1_14 : AnchorEnclosed {fmt_q(D1)} ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D1)}) 14 tbl1_14 := by")
        lines.append(f"    have heq : ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D1)} : ℚ) = aCanon_{id1} := by norm_num [aCanon_{id1}]")
        lines.append(f"    rw [heq]; exact enc.enc14_{id1}")
        lines.append(f"  have hE1_22 : AnchorEnclosed {fmt_q(D1)} ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D1)}) 22 tbl1_22 := by")
        lines.append(f"    have heq : ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D1)} : ℚ) = aCanon_{id1} := by norm_num [aCanon_{id1}]")
        lines.append(f"    rw [heq]; exact enc.enc22_{id1}")

    # Pure-kernel variational witness bridge directly from MPSCerts.Chord_XX.variational_bound!
    lines.append(f"""  have hvar : ∀ (n_t : ℕ) (hnt : n_t = 112) (D' : ℝ), (({fmt_q(D0)} : ℚ) : ℝ) ≤ D' → D' ≤ (({fmt_q(D1)} : ℚ) : ℝ) →
      ∃ ψ : Spin1Cfg n_t → ℝ, 0 < dotProduct ψ ψ ∧
        dotProduct ψ ((H_spin1 n_t (by omega) D' rotI).mulVec ψ) +
          (((({fmt_q(a0)} : ℚ) : ℝ) + (({fmt_q(a1)} : ℚ) : ℝ) * D') * (n_t : ℝ)) * dotProduct ψ ψ ≤ 0 := by
    intro n_t hnt D' h0 h1
    have h0' : {fmt_r(D0)} ≤ D' := by push_cast at h0; linarith
    have h1' : D' ≤ {fmt_r(D1)} := by push_cast at h1; linarith
    have hv := HaldaneMacroBand.MPSCerts.Chord_{idx:02d}.variational_bound D' h0' h1' (L := n_t) ⟨56, by omega⟩ (by omega)
    have ha0 : (HaldaneMacroBand.MPSCerts.Chord_{idx:02d}.aIntQ : ℝ) = (({fmt_q(a0)} : ℚ) : ℝ) := by
      norm_num [HaldaneMacroBand.MPSCerts.Chord_{idx:02d}.aIntQ]
    have ha1 : (HaldaneMacroBand.MPSCerts.Chord_{idx:02d}.aSlQ : ℝ) = (({fmt_q(a1)} : ℚ) : ℝ) := by
      norm_num [HaldaneMacroBand.MPSCerts.Chord_{idx:02d}.aSlQ]
    simpa only [ha0, ha1] using hv""")

    lines.append("  intro D hlo hhi L hLeven hLge")
    for j in range(K):
        if n_rounds == 4:
            lines.append(f"  have hs{j} := subchord_gap_896_of_var tbl0_14 tbl1_14 tbl0_22 tbl1_22 sub{j} sub{j}_valid hE0_14 hE1_14 hE0_22 hE1_22 hvar")
        else:
            lines.append(f"  have hs{j} := subchord_gap_1792_of_var tbl0_14 tbl1_14 tbl0_22 tbl1_22 sub{j} sub{j}_p5 sub{j}_q5 sub{j}_valid hE0_14 hE1_14 hE0_22 hE1_22 hvar")

    if K == 1:
        lines.append("  exact hs0 D (by dsimp [sub0]; push_cast; linarith) (by dsimp [sub0]; push_cast; linarith) L hLeven hLge")
    else:
        for j in range(K - 1):
            mid_q = D0 + F(j + 1, K) * (D1 - D0)
            indent = "  " + "  " * j
            lines.append(f"{indent}by_cases hm{j} : D ≤ ({fmt_q(mid_q)} : ℝ)")
            lines.append(f"{indent}· exact hs{j} D (by dsimp [sub{j}]; push_cast; linarith) (by dsimp [sub{j}]; push_cast; linarith) L hLeven hLge")
            if j == K - 2:
                lines.append(f"{indent}· exact hs{j+1} D (by dsimp [sub{j+1}]; push_cast; linarith) (by dsimp [sub{j+1}]; push_cast; linarith) L hLeven hLge")
            else:
                lines.append(f"{indent}·")

    lines.append(f"\nend HaldaneMacroBand.Chords.Chord_{idx:02d}\n")
    return "\n".join(lines)


def render_macro_band_theorem_lean(chords_sorted: list[dict], band_tag: str) -> str:
    imports = ["import Mathlib.Tactic", "import HaldaneMacroBand.D4IntervalFilter", "import HaldaneMacroBand.AnchorData"]
    for ch in chords_sorted:
        imports.append(f"import HaldaneMacroBand.Chords.Chord_{ch['chord_idx']:02d}")

    def emit_band_thm(thm_name: str, sub_chords: list[dict], force_1792: bool) -> str:
        D_min = sub_chords[0]["D0"]
        D_max = sub_chords[-1]["D1"]
        for i in range(len(sub_chords) - 1):
            require(sub_chords[i]["D1"] == sub_chords[i + 1]["D0"],
                    f"Band gap between {sub_chords[i]['D1']} and {sub_chords[i+1]['D0']}")
        any_5 = any(int(c["n_rounds"]) == 5 for c in sub_chords)
        use_1792 = force_1792 or any_5
        L_min = 1792 if use_1792 else 896
        gap_den = 704 if use_1792 else 352
        out = [f"""theorem {thm_name} (enc : MacroBandEnclosures) :
    ∀ D : ℝ, ({fmt_q(D_min)} : ℝ) ≤ D → D ≤ ({fmt_q(D_max)} : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : {L_min} ≤ L,
        ∃ k₀ : Spin1Cfg L,
          (∀ k : Spin1Cfg L,
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
          (∀ k : Spin1Cfg L, k ≠ k₀ →
            Real.log 20 / {gap_den} <
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
                (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀) := by
  intro D hlo hhi L hLeven hLge"""]

        def call_chord(c: dict) -> str:
            idx = c["chord_idx"]
            if int(c["n_rounds"]) == 4:
                base = f"HaldaneMacroBand.Chords.Chord_{idx:02d}.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)"
                if use_1792:
                    return f"gap_896_to_1792 hLge ({base})"
                return base
            else:
                return f"HaldaneMacroBand.Chords.Chord_{idx:02d}.chord_gap_1792 enc D (by linarith) (by linarith) L hLeven hLge"

        def emit_split(lo_idx: int, hi_idx: int, indent: str) -> None:
            if lo_idx == hi_idx:
                out.append(f"{indent}exact {call_chord(sub_chords[lo_idx])}")
                return
            mid = (lo_idx + hi_idx) // 2
            cut = sub_chords[mid]["D1"]
            out.append(f"{indent}by_cases hc_{lo_idx}_{mid} : D ≤ ({fmt_q(cut)} : ℝ)")
            out.append(f"{indent}·")
            emit_split(lo_idx, mid, indent + "  ")
            out.append(f"{indent}·")
            emit_split(mid + 1, hi_idx, indent + "  ")

        emit_split(0, len(sub_chords) - 1, "  ")
        out.append(f"""
theorem {thm_name}_charpoly (enc : MacroBandEnclosures) :
    ∀ D : ℝ, ({fmt_q(D_min)} : ℝ) ≤ D → D ≤ ({fmt_q(D_max)} : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : {L_min} ≤ L,
        ∃ (E₀ : ℝ) (rest : Multiset ℝ),
          (H_spin1 L (by omega) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
          rest.card + 1 = 3 ^ L ∧
          ∀ E ∈ rest, Real.log 20 / {gap_den} < E - E₀ :=
  fun D hlo hhi L hLeven hLge =>
    charpoly_gap_of_eig_gap (by omega) ({thm_name} enc D hlo hhi L hLeven hLge)
""")
        return "\n".join(out) + "\n"

    chunks = [
        "\n".join(imports),
        f"""
/-!
# Unbroken Macroscopic Continuous-Band Spin-1 Haldane Gap Theorems (`MacroBandTheorem`)

Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)
Auto-generated deterministically by `scripts/24_emit_macro_band_lean.py` (mode: `{band_tag}`).

Zero `sorry`, zero `native_decide`, zero external variational/symmetry/filter/convexity oracles!
Each unique GPU anchor appears **exactly once** in `MacroBandEnclosures`.
-/

namespace HaldaneMacroBand.MacroBandTheorem

open Matrix PurityBootstrap.Spin1Hamiltonian
open HaldaneMacroBand.D4IntervalFilter HaldaneMacroBand.AnchorData
""",
    ]

    # Option A subset: [-1/20, +1/20]
    opt_a = [c for c in chords_sorted if c["D0"] >= F(-1, 20) and c["D1"] <= F(1, 20)]
    if opt_a and opt_a[0]["D0"] == F(-1, 20) and opt_a[-1]["D1"] == F(1, 20):
        chunks.append(emit_band_thm("haldane_option_a_band_gap_896", opt_a, force_1792=False))

    # Option B subset: [-1/10, +3/20]
    opt_b = [c for c in chords_sorted if c["D0"] >= F(-1, 10) and c["D1"] <= F(3, 20)]
    if opt_b and opt_b[0]["D0"] == F(-1, 10) and opt_b[-1]["D1"] == F(3, 20):
        chunks.append(emit_band_thm("haldane_option_b_band_gap_896", opt_b, force_1792=False))

    any_5_all = any(int(c["n_rounds"]) == 5 for c in chords_sorted)

    # Largest contiguous 4-round (L >= 896) core band (only if full band needs 5 rounds)
    core_896 = [c for c in chords_sorted if int(c["n_rounds"]) == 4]
    if any_5_all and len(core_896) > len(opt_b):
        # Verify contiguous
        if all(core_896[i]["D1"] == core_896[i + 1]["D0"] for i in range(len(core_896) - 1)):
            chunks.append(emit_band_thm("haldane_option_c_core_band_gap_896", core_896, force_1792=False))

    # Full Option C band: [-3/20, +1/4]
    if chords_sorted[0]["D0"] == F(-3, 20) and chords_sorted[-1]["D1"] == F(1, 4):
        name = "haldane_option_c_macro_band_gap_1792" if any_5_all else "haldane_option_c_macro_band_gap_896"
        chunks.append(emit_band_thm(name, chords_sorted, force_1792=any_5_all))

    chunks.append("\nend HaldaneMacroBand.MacroBandTheorem\n")
    return "\n".join(chunks)


def _no_dup_pairs(pairs: list[tuple[str, object]]) -> dict:
    d: dict = {}
    for k, v in pairs:
        if k in d:
            raise RuntimeError(f"Duplicate JSON key: {k}")
        d[k] = v
    return d


def load_json_exact(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"), parse_float=F, object_pairs_hook=_no_dup_pairs)


def load_gpu_entries(paths: list[Path]) -> dict[F, dict[tuple[int, str], dict]]:
    by_D: dict[F, dict[tuple[int, str], dict]] = {}
    for p in paths:
        data = load_json_exact(p)
        for e in data.get("entries", {}).values():
            D = F(int(e["p_D"]), int(e["S_H"]))
            ns = (int(e["n"]), str(e["seam"]))
            by_D.setdefault(D, {})[ns] = e
    return by_D


def _synth_one_worker(payload: tuple) -> dict:
    cm, t0_14, t0_22, t1_14, t1_22 = payload
    n_rounds, subs = synthesize_chord_partition(cm["D0"], cm["D1"], cm["a0"], cm["a1"], t0_14, t1_14, t0_22, t1_22)
    return {
        **cm, "n_rounds": n_rounds, "subs": subs,
        "tbl0_14": t0_14, "tbl0_22": t0_22, "tbl1_14": t1_14, "tbl1_22": t1_22,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--enclosures", type=Path, nargs="+", required=True)
    ap.add_argument("--mps-certs", type=Path, default=DATA_DIR / "mps_chord_certs_all32.json")
    ap.add_argument("--chords", type=str, default="all", help="'all' or comma-separated chord_idx list")
    ap.add_argument("--out-json", type=Path, default=DATA_DIR / "macro_band_filter_certs.json")
    ap.add_argument("--jobs", type=int, default=1, help="Parallel worker processes for synthesis mode")
    ap.add_argument("--check", action="store_true", help="Pure-stdlib verification & bit-exact check mode")
    ap.add_argument("--reuse-json", action="store_true", help="Re-verify saved --out-json and re-emit Lean without re-synthesizing")
    args = ap.parse_args()

    require(not (args.check and args.reuse_json), "--check and --reuse-json are mutually exclusive!")
    t0 = time.monotonic()
    gpu_by_D = load_gpu_entries(args.enclosures)
    mps_db = load_json_exact(args.mps_certs)["chords"]

    if args.chords == "all":
        sel_indices = list(range(len(mps_db)))
        band_tag = "option_c_full_32chords"
    else:
        sel_indices = [int(x.strip()) for x in args.chords.split(",") if x.strip()]
        band_tag = f"subset_{len(sel_indices)}chords"

    sel_mps = [c for c in mps_db if int(c["chord_idx"]) in sel_indices]
    require(len(sel_mps) == len(sel_indices), "Missing chord_idx in MPS certs!")

    # Extract exact rational (D0, D1, a0, a1) from each MPS cert
    chord_meta = []
    for c in sel_mps:
        cd = int(c["c_den"])
        ep0 = c["ep0"]["base"] if "base" in c["ep0"] else c["ep0"]
        ep1 = c["ep1"]["base"] if "base" in c["ep1"] else c["ep1"]
        D0 = F(int(ep0["D_num"]), cd)
        D1 = F(int(ep1["D_num"]), cd)
        aD0 = F(int(ep0["a_num"]), cd)
        aD1 = F(int(ep1["a_num"]), cd)
        a1 = (aD1 - aD0) / (D1 - D0)
        a0 = aD0 - a1 * D0
        require(a0 + a1 * D0 == aD0 and a0 + a1 * D1 == aD1, "Endpoint affine mismatch")
        chord_meta.append({
            "chord_idx": int(c["chord_idx"]),
            "D0": D0, "D1": D1, "a0": a0, "a1": a1, "aD0": aD0, "aD1": aD1,
        })
    chord_meta.sort(key=lambda x: x["D0"])

    # Determine unique anchors and canonical a_canon (from lowest-D chord touching each anchor)
    canon_a: dict[F, F] = {}
    for cm in chord_meta:
        canon_a.setdefault(cm["D0"], cm["aD0"])
        canon_a.setdefault(cm["D1"], cm["aD1"])

    canonical_anchors = []
    anc_map: dict[F, dict] = {}
    for D in sorted(canon_a):
        require(D in gpu_by_D and len(gpu_by_D[D]) == 44,
                f"Anchor D={D} ({float(D):+.4f}) missing or incomplete in GPU enclosures ({len(gpu_by_D.get(D, {}))}/44)")
        tbl14 = build_anchor_table_from_gpu(gpu_by_D[D], 14, canon_a[D])
        tbl22 = build_anchor_table_from_gpu(gpu_by_D[D], 22, canon_a[D])
        anc = {
            "D": D, "ident": anchor_ident(D), "a_canon": canon_a[D],
            "tbl14": tbl14, "tbl22": tbl22,
        }
        canonical_anchors.append(anc)
        anc_map[D] = anc

    chords_built = []
    if args.check or args.reuse_json:
        saved = load_json_exact(args.out_json)
        saved_by_idx = {int(c["chord_idx"]): c for c in saved["chords"]}
        for cm in chord_meta:
            idx = cm["chord_idx"]
            anc0, anc1 = anc_map[cm["D0"]], anc_map[cm["D1"]]
            t0_14 = anc0["tbl14"] if cm["aD0"] == anc0["a_canon"] else rescale_anchor_table_taylor5(anc0["a_canon"], cm["aD0"], 14, anc0["tbl14"])
            t0_22 = anc0["tbl22"] if cm["aD0"] == anc0["a_canon"] else rescale_anchor_table_taylor5(anc0["a_canon"], cm["aD0"], 22, anc0["tbl22"])
            t1_14 = anc1["tbl14"] if cm["aD1"] == anc1["a_canon"] else rescale_anchor_table_taylor5(anc1["a_canon"], cm["aD1"], 14, anc1["tbl14"])
            t1_22 = anc1["tbl22"] if cm["aD1"] == anc1["a_canon"] else rescale_anchor_table_taylor5(anc1["a_canon"], cm["aD1"], 22, anc1["tbl22"])
            if cm["aD0"] != anc0["a_canon"]:
                require(check_shift_rescale_exact(anc0["a_canon"], cm["aD0"], 14, anc0["tbl14"], t0_14), f"Chord_{idx:02d} rs0_14 failed")
                require(check_shift_rescale_exact(anc0["a_canon"], cm["aD0"], 22, anc0["tbl22"], t0_22), f"Chord_{idx:02d} rs0_22 failed")
            if cm["aD1"] != anc1["a_canon"]:
                require(check_shift_rescale_exact(anc1["a_canon"], cm["aD1"], 14, anc1["tbl14"], t1_14), f"Chord_{idx:02d} rs1_14 failed")
                require(check_shift_rescale_exact(anc1["a_canon"], cm["aD1"], 22, anc1["tbl22"], t1_22), f"Chord_{idx:02d} rs1_22 failed")
            sc_saved = saved_by_idx[idx]
            subs = [subchord_from_json(s) for s in sc_saved["subs"]]
            for j, sc in enumerate(subs):
                require(check_subchord_exact(t0_14, t1_14, t0_22, t1_22, sc), f"Chord_{idx:02d} sub{j} exact check failed!")
            chords_built.append({
                **cm, "n_rounds": int(sc_saved["n_rounds"]), "subs": subs,
                "tbl0_14": t0_14, "tbl0_22": t0_22, "tbl1_14": t1_14, "tbl1_22": t1_22,
            })
        expected_files: dict[Path, str] = {
            LEAN_DIR / "AnchorData.lean": render_anchor_data_lean(canonical_anchors),
            LEAN_DIR / "MacroBandTheorem.lean": render_macro_band_theorem_lean(chords_built, band_tag),
        }
        for ch in chords_built:
            expected_files[LEAN_DIR / "Chords" / f"Chord_{ch['chord_idx']:02d}.lean"] = render_chord_lean(
                ch, anc_map[ch["D0"]], anc_map[ch["D1"]]
            )
        if args.reuse_json:
            (LEAN_DIR / "Chords").mkdir(parents=True, exist_ok=True)
            for p, content in expected_files.items():
                p.write_text(content)
            print(f"[REUSE-EMIT DONE] Re-verified & wrote {len(expected_files)} Lean files in {time.monotonic()-t0:.2f}s!", flush=True)
            return
        for p, content in expected_files.items():
            require(p.exists(), f"Missing emitted Lean file: {p}")
            require(p.read_text() == content, f"Bit-exact mismatch in {p}")
        print(f"[CHECK PASS] Verified {len(canonical_anchors)} unique GPU anchors, {len(chords_built)} chords, "
              f"and {len(expected_files)} Lean files bit-for-bit in {time.monotonic()-t0:.2f}s!", flush=True)
        return

    # Synthesis mode
    work_items = []
    for cm in chord_meta:
        anc0, anc1 = anc_map[cm["D0"]], anc_map[cm["D1"]]
        t0_14 = anc0["tbl14"] if cm["aD0"] == anc0["a_canon"] else rescale_anchor_table_taylor5(anc0["a_canon"], cm["aD0"], 14, anc0["tbl14"])
        t0_22 = anc0["tbl22"] if cm["aD0"] == anc0["a_canon"] else rescale_anchor_table_taylor5(anc0["a_canon"], cm["aD0"], 22, anc0["tbl22"])
        t1_14 = anc1["tbl14"] if cm["aD1"] == anc1["a_canon"] else rescale_anchor_table_taylor5(anc1["a_canon"], cm["aD1"], 14, anc1["tbl14"])
        t1_22 = anc1["tbl22"] if cm["aD1"] == anc1["a_canon"] else rescale_anchor_table_taylor5(anc1["a_canon"], cm["aD1"], 22, anc1["tbl22"])
        if cm["aD0"] != anc0["a_canon"]:
            require(check_shift_rescale_exact(anc0["a_canon"], cm["aD0"], 14, anc0["tbl14"], t0_14), f"rs0_14 failed")
            require(check_shift_rescale_exact(anc0["a_canon"], cm["aD0"], 22, anc0["tbl22"], t0_22), f"rs0_22 failed")
        if cm["aD1"] != anc1["a_canon"]:
            require(check_shift_rescale_exact(anc1["a_canon"], cm["aD1"], 14, anc1["tbl14"], t1_14), f"rs1_14 failed")
            require(check_shift_rescale_exact(anc1["a_canon"], cm["aD1"], 22, anc1["tbl22"], t1_22), f"rs1_22 failed")
        work_items.append((cm, t0_14, t0_22, t1_14, t1_22))

    if args.jobs > 1 and len(work_items) > 1:
        with concurrent.futures.ProcessPoolExecutor(max_workers=args.jobs) as ex:
            results = list(ex.map(_synth_one_worker, work_items))
    else:
        results = [_synth_one_worker(w) for w in work_items]

    out_json_chords = []
    for res in results:
        idx = res["chord_idx"]
        n_rounds = res["n_rounds"]
        subs = res["subs"]
        worst_p = max(float(s["rounds"][-1][0]) for s in subs)
        worst_q = max(float(s["rounds"][-1][1]) for s in subs)
        print(f"  [OK] Chord_{idx:02d} [{float(res['D0']):+.4f}, {float(res['D1']):+.4f}]: "
              f"K={len(subs)} rounds={n_rounds} (L>={896 if n_rounds==4 else 1792}) "
              f"worst_p={worst_p:.2e} worst_q={worst_q:.2e}", flush=True)
        chords_built.append(res)
        out_json_chords.append({
            "chord_idx": idx, "D0": q_to_str(res["D0"]), "D1": q_to_str(res["D1"]),
            "a0": q_to_str(res["a0"]), "a1": q_to_str(res["a1"]),
            "n_rounds": n_rounds, "subs": [subchord_to_json(s) for s in subs],
        })

    (LEAN_DIR / "Chords").mkdir(parents=True, exist_ok=True)
    (LEAN_DIR / "AnchorData.lean").write_text(render_anchor_data_lean(canonical_anchors))
    for ch in chords_built:
        (LEAN_DIR / "Chords" / f"Chord_{ch['chord_idx']:02d}.lean").write_text(
            render_chord_lean(ch, anc_map[ch["D0"]], anc_map[ch["D1"]])
        )
    (LEAN_DIR / "MacroBandTheorem.lean").write_text(render_macro_band_theorem_lean(chords_built, band_tag))

    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    args.out_json.write_text(json.dumps({
        "band_tag": band_tag,
        "unique_anchors": len(canonical_anchors),
        "n_chords": len(chords_built),
        "chords": out_json_chords,
    }, indent=2) + "\n")
    print(f"\n[EMIT DONE] {len(canonical_anchors)} anchors, {len(chords_built)} chords -> {args.out_json} in {time.monotonic()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
