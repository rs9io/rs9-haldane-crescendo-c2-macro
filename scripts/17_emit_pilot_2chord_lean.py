#!/usr/bin/env python3
"""
Exact Rational (Q) Sub-Chord Certificate Synthesizer & Lean 4 Emitter!
Produces the Release Criterion 2-Chord Pilot (lean/HaldaneMacroBand/Pilot2Chord.lean):
  1. Central chord    [+0.000, +0.025] (K = 2 sub-chords [0, 1/2] and [1/2, 1])
  2. Off-center chord [+0.125, +0.140] (K = 2 sub-chords [0, 1/2] and [1/2, 1])
Every single check in checkSubChordD4 is verified in exact Python Fraction/int arithmetic
matching D4IntervalFilter.lean 100% identically before emitting Lean!
"""
from __future__ import annotations

import importlib
import json
import math
import sys
import time
from fractions import Fraction as F
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
DATA_DIR = ROOT / "data"
RESULTS_DIR = ROOT / "results"
LEAN_DIR = ROOT / "lean" / "HaldaneMacroBand"

# Sector order matching D4IntervalFilter.lean & Spin1Transfer.lean:
# 0 = A1 (mult 1), 1 = B (mult 2), 2 = A2 (mult 1), 3 = E (mult 2)
# Seam order matching seamMat: 0 = I, 1 = Rz, 2 = Rx, 3 = R4
SEAM_ORDER = ("I", "Rz", "Rx", "R4")
D4_WEIGHTS = [
    (F(1, 8), F(1, 8), F(1, 2), F(1, 4)),   # 0: A1
    (F(1, 8), F(1, 8), F(0),    F(-1, 4)),  # 1: B
    (F(1, 8), F(1, 8), F(-1, 2), F(1, 4)),  # 2: A2
    (F(1, 4), F(-1, 4), F(0),   F(0)),      # 3: E
]


def ceil_grid(x: F, den: int) -> F:
    num = (x.numerator * den + x.denominator - 1) // x.denominator
    return F(num, den)


def floor_grid(x: F, den: int) -> F:
    num = (x.numerator * den) // x.denominator
    return F(num, den)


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
    """Exact replica of D4IntervalFilter.affineEntryBounds."""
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


def synthesize_ray_exact(D0: F, D1: F, a1: F, tLo: F, tHi: F, b: int, tbl0, tbl1, sides, sec: int, sign: int):
    """Find a tight exact rational cap & integer polynomial q (len 6) passing check_ray14_exact!"""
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
        # First try trivial monomials x^{2m+4} (q = [0..1..0])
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
        assert best is not None, f"Could not synthesize ray for sec={sec}, sign={sign}"
    for _ in range(22):
        mid = 0.5 * (lo + hi)
        cand = find_q_for_cap(mid)
        if cand is not None:
            hi = mid
            best = cand
        else:
            lo = mid
    # Add tiny safety cushion (+1e-4) and re-check so integer coeffs stay small!
    for bump in (0.0, 2e-4, 5e-4):
        cand = find_q_for_cap(hi + bump)
        if cand is not None:
            best = cand
            break
    return sign, best[0], best[1]


def build_anchor_table_from_spec(spec_anchor: dict, b: int, a_shift: F, eps_z: F = F(1, 10**9)):
    """Build exact rational AnchorTable (11 x 4 list of (zLo, zHi, vLo, vHi)) with outward 10^9 grid."""
    a_f = float(a_shift)
    tbl = []
    for n in range(4, 15):
        row = []
        sn = spec_anchor[str(n)]
        for s in SEAM_ORDER:
            zt = vt = 0.0
            for e, mult, v_exp in sn[s]:
                w = mult * math.exp(-b * (e + a_f * n))
                zt += w
                vt += w * v_exp
            z_q = F(zt).limit_denominator(10**11)
            v_q = F(vt).limit_denominator(10**11)
            z_lo = max(F(0), floor_grid(z_q - eps_z, 10**9))
            z_hi = ceil_grid(z_q + eps_z, 10**9)
            v_lo = max(F(0), floor_grid(v_q - n * eps_z, 10**9))
            v_hi = ceil_grid(v_q + n * eps_z, 10**9)
            row.append((z_lo, z_hi, v_lo, v_hi))
        tbl.append(row)
    return tbl


def synthesize_subchord_cert(D0: F, D1: F, a0: F, a1: F, tLo: F, tHi: F,
                             tbl0_14, tbl1_14, tbl0_22, tbl1_22):
    sides14 = choose_sides(D0, D1, a1, tLo, tHi, 14, tbl0_14, tbl1_14)
    sides22 = choose_sides(D0, D1, a1, tLo, tHi, 22, tbl0_22, tbl1_22)

    rays14, rays22 = [], []
    for sec in range(4):
        rays14.append(synthesize_ray_exact(D0, D1, a1, tLo, tHi, 14, tbl0_14, tbl1_14, sides14, sec, +1))
        rays14.append(synthesize_ray_exact(D0, D1, a1, tLo, tHi, 14, tbl0_14, tbl1_14, sides14, sec, -1))
        rays22.append(synthesize_ray_exact(D0, D1, a1, tLo, tHi, 22, tbl0_22, tbl1_22, sides22, sec, +1))
        rays22.append(synthesize_ray_exact(D0, D1, a1, tLo, tHi, 22, tbl0_22, tbl1_22, sides22, sec, -1))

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
        assert o8 < 1, f"other_8 >= 1: {float(o8)}"
        lo_a, lo_b = 0.01, min(float(caps14[0]) ** (1 / 14), float(ms[0]) ** (1 / 14)) - 1e-7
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
        assert lo14_lo > 0 and lo14_lo <= lo_q ** 14 <= lo14_hi
        assert capped_mass_q(ms[0], lo14_hi, 8) + o8 < 1
        assert lo14_lo <= ms[0]
        return lo_q, lo14_lo, lo14_hi, o8

    lo14, lo14_14_lo, lo14_14_hi, o14_8 = find_lo(m14, caps14_14)
    lo22, lo22_14_lo, lo22_14_hi, o22_8 = find_lo(m22, caps22_14)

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

    # 4 upward-rounded bootstrap rounds
    p_cur, q_cur = p0, q0
    rounds = [(p0, q0)]
    for _ in range(4):
        p_nxt = ceil_grid(fQ(1 - (1 - p_cur) ** 2 * (1 - q_cur)), 10**7)
        assert 0 <= p_nxt < 1
        q_nxt = ceil_grid(fQ(1 - (1 - q_cur) ** 2 * (1 - p_nxt)), 10**7)
        assert 0 <= q_nxt < 1
        p_cur, q_cur = p_nxt, q_nxt
        rounds.append((p_cur, q_cur))
    assert rounds[4][0] < F(1, 100) and rounds[4][1] < F(1, 100), f"Bootstrap failed: {rounds}"

    return {
        "D0": D0, "D1": D1, "a0": a0, "a1": a1, "tLo": tLo, "tHi": tHi,
        "sides14": sides14, "sides22": sides22,
        "rays14": rays14, "rays22": rays22,
        "lo14": lo14, "lo14_14_lo": lo14_14_lo, "lo14_14_hi": lo14_14_hi,
        "cap14_14": caps14_14, "u112_ceil": u112_ceil, "relTail": relTail,
        "lo22": lo22, "lo22_14_lo": lo22_14_lo, "lo22_14_hi": lo22_14_hi,
        "cap22_14": caps22_14, "rounds": rounds,
    }


def fmt_q(x: F) -> str:
    if x.denominator == 1:
        return f"({x.numerator} : ℚ)" if x.numerator < 0 else str(x.numerator)
    return f"({x.numerator} / {x.denominator})"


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


def main():
    t0 = time.monotonic()
    db = json.loads((DATA_DIR / "phase1_option_ab_15anchors_4_14.json").read_text())
    mps_res = json.loads((RESULTS_DIR / "phase1_option_b_15anchors_chi16_24.json").read_text())
    spec_db = db["spectra_with_V"]

    pilot_specs = [
        ("central", "+0.000", "+0.025"),
        ("wing",    "+0.125", "+0.140"),
    ]
    lean_chunks = ["""import Mathlib.Tactic
import HaldaneMacroBand.D4IntervalFilter

/-!
# Pre-GPU Live 2-Chord Lean 4 Pilot (Central `[0, 1/40]` + Off-Center Wing `[1/8, 7/50]`)

Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)
Date: 2 December 2026

Pure-kernel (`decide +kernel`, zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`)
pre-GPU release-gate pilot verifying TWO full continuous chords (`K = 2` affine half-chords each,
4 sub-chords total) directly on concrete `H_spin1 L _ D rotI` (`L ≥ 896`, `γ > Real.log 20 / 352`)!
-/

namespace HaldaneMacroBand.Pilot2Chord

open Matrix PurityBootstrap.Spin1Hamiltonian
open HaldaneMacroBand.ConvexTLC HaldaneMacroBand.D4IntervalFilter
"""]

    for tag, k0, k1 in pilot_specs:
        # Look up exact chi=24 midpoint MPS affine shift (a0, a1)
        ch_info = next(r for r in mps_res["chords"] if r["k0"] == k0 and r["k1"] == k1)["chi"]["24"]
        D0 = F(round(float(k0) * 200), 200)
        D1 = F(round(float(k1) * 200), 200)
        a0 = F(ch_info["a0"])
        a1 = F(ch_info["a1"])
        aD0 = a0 + a1 * D0
        aD1 = a0 + a1 * D1

        t0_14 = build_anchor_table_from_spec(spec_db[k0], 14, aD0)
        t1_14 = build_anchor_table_from_spec(spec_db[k1], 14, aD1)
        t0_22 = build_anchor_table_from_spec(spec_db[k0], 22, aD0)
        t1_22 = build_anchor_table_from_spec(spec_db[k1], 22, aD1)

        c0 = synthesize_subchord_cert(D0, D1, a0, a1, F(0), F(1, 2), t0_14, t1_14, t0_22, t1_22)
        c1 = synthesize_subchord_cert(D0, D1, a0, a1, F(1, 2), F(1), t0_14, t1_14, t0_22, t1_22)
        print(f"[OK] {tag} [{k0}, {k1}]: sub0 p4={float(c0['rounds'][4][0]):.2e} q4={float(c0['rounds'][4][1]):.2e} | "
              f"sub1 p4={float(c1['rounds'][4][0]):.2e} q4={float(c1['rounds'][4][1]):.2e}", flush=True)

        lean_chunks.append(f"""
def {tag}_tbl0_14 : AnchorTable := {fmt_table(t0_14)}
def {tag}_tbl1_14 : AnchorTable := {fmt_table(t1_14)}
def {tag}_tbl0_22 : AnchorTable := {fmt_table(t0_22)}
def {tag}_tbl1_22 : AnchorTable := {fmt_table(t1_22)}

{fmt_cert(f"{tag}_sub0", c0)}
{fmt_cert(f"{tag}_sub1", c1)}

theorem {tag}_sub0_valid : checkSubChordD4 {tag}_tbl0_14 {tag}_tbl1_14 {tag}_tbl0_22 {tag}_tbl1_22 {tag}_sub0 = true := by
  decide +kernel

theorem {tag}_sub1_valid : checkSubChordD4 {tag}_tbl0_14 {tag}_tbl1_14 {tag}_tbl0_22 {tag}_tbl1_22 {tag}_sub1 = true := by
  decide +kernel

theorem pilot_{tag}_chord_gap
    (hE0_14 : AnchorEnclosed {fmt_q(D0)} ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D0)}) 14 {tag}_tbl0_14)
    (hE1_14 : AnchorEnclosed {fmt_q(D1)} ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D1)}) 14 {tag}_tbl1_14)
    (hE0_22 : AnchorEnclosed {fmt_q(D0)} ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D0)}) 22 {tag}_tbl0_22)
    (hE1_22 : AnchorEnclosed {fmt_q(D1)} ({fmt_q(a0)} + {fmt_q(a1)} * {fmt_q(D1)}) 22 {tag}_tbl1_22)
    {{n_trial : ℕ}} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_D0 : dotProduct ψ (H_spin1_shifted n_trial (by omega) ({fmt_q(D0)} : ℝ) (({fmt_q(a0)} : ℝ) + ({fmt_q(a1)} : ℝ) * ({fmt_q(D0)} : ℝ)) rotI *ᵥ ψ) ≤ 0)
    (hψ_D1 : dotProduct ψ (H_spin1_shifted n_trial (by omega) ({fmt_q(D1)} : ℝ) (({fmt_q(a0)} : ℝ) + ({fmt_q(a1)} : ℝ) * ({fmt_q(D1)} : ℝ)) rotI *ᵥ ψ) ≤ 0) :
    ∀ D : ℝ, ({fmt_q(D0)} : ℝ) ≤ D → D ≤ ({fmt_q(D1)} : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : 896 ≤ L,
        ∃ k₀ : Spin1Cfg L,
          (∀ k : Spin1Cfg L,
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
          (∀ k : Spin1Cfg L, k ≠ k₀ →
            Real.log 20 / 352 <
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
                (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀) := by
  intro D hlo hhi L hLeven hLge
  have h0 := subchord_physical_spin1_gap_896 {tag}_tbl0_14 {tag}_tbl1_14 {tag}_tbl0_22 {tag}_tbl1_22 {tag}_sub0
    {tag}_sub0_valid hE0_14 hE1_14 hE0_22 hE1_22 hn_trial ψ hψ_nz hψ_D0 hψ_D1
  have h1 := subchord_physical_spin1_gap_896 {tag}_tbl0_14 {tag}_tbl1_14 {tag}_tbl0_22 {tag}_tbl1_22 {tag}_sub1
    {tag}_sub1_valid hE0_14 hE1_14 hE0_22 hE1_22 hn_trial ψ hψ_nz hψ_D0 hψ_D1
  by_cases hmid : D ≤ ({fmt_q((D0 + D1) / 2)} : ℝ)
  · exact h0 D (by dsimp [{tag}_sub0]; push_cast; linarith) (by dsimp [{tag}_sub0]; push_cast; linarith) L hLeven hLge
  · exact h1 D (by dsimp [{tag}_sub1]; push_cast; linarith) (by dsimp [{tag}_sub1]; push_cast; linarith) L hLeven hLge
""")

    lean_chunks.append("\nend HaldaneMacroBand.Pilot2Chord\n")
    out_path = LEAN_DIR / "Pilot2Chord.lean"
    out_path.write_text("\n".join(lean_chunks))
    print(f"Wrote {out_path} in {time.monotonic() - t0:.1f}s!")


if __name__ == "__main__":
    main()
