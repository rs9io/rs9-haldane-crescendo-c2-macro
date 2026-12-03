#!/usr/bin/env python3
"""
Synthesize & verify pure-kernel Lean 4 `WSymmChordCert0` (`r_neg = 0`, two-endpoint)
continuous-chord variational MPS certificates (`lean/HaldaneMacroBand/MPSCerts/Chord_XX.lean`)!

Each emitted module proves, completely inside Lean 4's kernel (`decide +kernel`, zero `sorry`,
zero `native_decide`, zero external variational oracle):
    ∀ D : ℝ, D0 ≤ D → D ≤ D1 → ∀ {L : ℕ}, Even L → L₀ ≤ L →
      ∃ ψ : Spin1Cfg L → ℝ, 0 < dotProduct ψ ψ ∧
        dotProduct ψ ((H_spin1 L _ D rotI).mulVec ψ) +
          ((a_int + a_sl * D) * L) * dotProduct ψ ψ ≤ 0

Supports `--chords 0,1,...` or `--all` and `--check` pure-stdlib bit-exact regeneration!
Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
"""
from __future__ import annotations

import os
os.environ["OMP_NUM_THREADS"] = "4"
os.environ["OPENBLAS_NUM_THREADS"] = "4"
os.environ["MKL_NUM_THREADS"] = "4"

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as F
import json
import math
from pathlib import Path
import time

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
LEAN_MPS_DIR = ROOT / "lean" / "HaldaneMacroBand" / "MPSCerts"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"REQUIRE FAILED: {msg}")


# ==============================================================================
# 1. Exact Pure-Integer Verifier Mirroring `MPSBlockCheckers.lean` & `MPSChordCert.lean`
# ==============================================================================

def round_div(a: int, b: int) -> int:
    if a >= 0:
        return (2 * a + b) // (2 * b)
    return -((2 * (-a) + b) // (2 * b))


def mat_mul_int(chi: int, A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    return [
        [sum(A[i][k] * B[k][j] for k in range(chi)) for j in range(chi)]
        for i in range(chi)
    ]


def trace_T2_int(chi: int, A: list[list[list[int]]]) -> int:
    tot = 0
    for s in range(3):
        for t in range(3):
            tr = sum(A[s][i][k] * A[t][k][i] for i in range(chi) for k in range(chi))
            tot += tr * tr
    return tot


def apply_T_trans_int(chi: int, A: list[list[list[int]]], V: list[list[int]]) -> list[list[int]]:
    out = [[0] * chi for _ in range(chi)]
    for s in range(3):
        As = A[s]
        tmp = [[sum(As[p][k] * V[p][l] for p in range(chi)) for l in range(chi)] for k in range(chi)]
        for k in range(chi):
            for l in range(chi):
                out[k][l] += sum(tmp[k][q] * As[q][l] for q in range(chi))
    return out


def apply_B_trans_from_P(chi: int, P: list[list[list[list[int]]]], D_num: int, a_num: int, c_den: int,
                         V: list[list[int]]) -> list[list[int]]:
    m_sz = [1, 0, -1]
    out = [[0] * chi for _ in range(chi)]

    def add_pair(coeff: int, Pst: list[list[int]], Psptp: list[list[int]]) -> None:
        if coeff == 0:
            return
        tmp = [[sum(Pst[p][k] * V[p][q] for p in range(chi)) for q in range(chi)] for k in range(chi)]
        for k in range(chi):
            for l in range(chi):
                out[k][l] += coeff * sum(tmp[k][q] * Psptp[q][l] for q in range(chi))

    for s in range(3):
        for t in range(3):
            c_diag = 2 * c_den * (m_sz[s] * m_sz[t]) + D_num * (m_sz[s] ** 2 + m_sz[t] ** 2) + 2 * a_num
            add_pair(c_diag, P[s][t], P[s][t])
    for (s, t, sp, tp) in [
        (0, 1, 1, 0), (1, 0, 0, 1), (1, 2, 2, 1), (2, 1, 1, 2),
        (0, 2, 1, 1), (1, 1, 0, 2), (1, 1, 2, 0), (2, 0, 1, 1),
    ]:
        add_pair(2 * c_den, P[s][t], P[sp][tp])
    return out


def check_CB_factorized(chi: int, A: list[list[list[int]]], D_num: int, a_num: int, c_den: int,
                        p_arr: list[int], m2n_arr: list[list[int]], CB_num: int, CB_den: int) -> bool:
    if c_den <= 0 or CB_den <= 0 or CB_num < 0:
        return False
    if any(x <= 0 for x in p_arr):
        return False
    P = [[mat_mul_int(chi, A[s], A[t]) for t in range(3)] for s in range(3)]
    for s in range(3):
        for t in range(3):
            if m2n_arr[s][t] < 0:
                return False
            for i in range(chi):
                if sum(abs(P[s][t][i][j]) * p_arr[j] for j in range(chi)) > m2n_arr[s][t] * p_arr[i]:
                    return False
    m_sz = [1, 0, -1]
    cb_diag = sum(
        abs(2 * c_den * (m_sz[s] * m_sz[t]) + D_num * (m_sz[s] ** 2 + m_sz[t] ** 2) + 2 * a_num)
        * (m2n_arr[s][t] ** 2)
        for s in range(3) for t in range(3)
    )
    cb_off = 2 * (
        m2n_arr[0][1] * m2n_arr[1][0]
        + m2n_arr[1][2] * m2n_arr[2][1]
        + m2n_arr[0][2] * m2n_arr[1][1]
        + m2n_arr[1][1] * m2n_arr[2][0]
    )
    return (cb_diag + 2 * c_den * cb_off) * CB_den <= CB_num * (2 * c_den)


def check_chol_fn(d: int, a_mat: list[list[int]], L: list[list[int]], margin: int) -> tuple[bool, int]:
    min_slack = 10**60
    for i in range(d):
        rowL = L[i]
        diag = a_mat[i][i] - sum(rowL[k] * rowL[k] for k in range(i + 1))
        off = 0
        for j in range(d):
            if j == i:
                continue
            colL = L[j]
            m = i + 1 if i <= j else j + 1
            dot = sum(rowL[k] * colL[k] for k in range(m))
            off += abs(a_mat[i][j] - dot)
        slack = diag - (off + margin)
        if slack < min_slack:
            min_slack = slack
        if slack < 0:
            return False, slack
    return True, min_slack


def check_pos_vec_fn(d: int, m_mat: list[list[int]], w_vec: list[int], u: list[int], q_num: int, q_den: int) -> bool:
    if q_den <= 0:
        return False
    for i in range(d):
        ui = u[i]
        if ui <= 0:
            return False
        if q_den * sum(abs(m_mat[i][j]) * u[j] for j in range(d)) > q_num * w_vec[i] * ui:
            return False
    return True


def pair_sgn_int(g: dict, p: tuple[int, int]) -> int:
    return g["sgn_arr"][p[0]] * g["sgn_arr"][p[1]]


def sig_pair(p: tuple[int, int]) -> tuple[int, int]:
    return (p[1], p[0])


def g_pair(g: dict, p: tuple[int, int]) -> tuple[int, int]:
    return (g["flip_arr"][p[0]], g["flip_arr"][p[1]])


def j_pair(g: dict, p: tuple[int, int]) -> tuple[int, int]:
    return (g["flip_arr"][p[1]], g["flip_arr"][p[0]])


def j_orbit_list(g: dict, tau: int, p: tuple[int, int]) -> list[tuple[tuple[int, int], int, bool]]:
    jp = j_pair(g, p)
    if jp == p:
        return [(p, 1, False)]
    return [(p, 1, False), (jp, tau * pair_sgn_int(g, p), True)]


def k4_orbit_list(g: dict, tauS: int, tauG: int, p: tuple[int, int]) -> list[tuple[tuple[int, int], int, bool]]:
    sp = sig_pair(p); gp = g_pair(g, p); jp = j_pair(g, p); sg = pair_sgn_int(g, p)
    out = [(p, 1, False)]
    if sp != p:
        out.append((sp, tauS, False))
    if gp != p and gp != sp:
        out.append((gp, tauG * sg, True))
    if jp != p and jp != sp and jp != gp:
        out.append((jp, tauS * tauG * sg, True))
    return out


def t_entry_int(A: list[list[list[int]]], pa: tuple[int, int], pb: tuple[int, int]) -> int:
    return (
        A[0][pa[0]][pb[0]] * A[0][pa[1]][pb[1]]
        + A[1][pa[0]][pb[0]] * A[1][pa[1]][pb[1]]
        + A[2][pa[0]][pb[0]] * A[2][pa[1]][pb[1]]
    )


def build_orb_W_M_exact(g: dict, orb_fn, reps: list[tuple[int, int]]) -> tuple[list[int], list[list[int]]]:
    d = len(reps)
    w_arr, u_arr, A = g["w_arr"], g["u_arr"], g["A"]
    W = []
    M = [[0] * d for _ in range(d)]
    orbs = [orb_fn(p) for p in reps]
    for a, pa in enumerate(reps):
        la = len(orbs[a])
        W.append(la * w_arr[pa[0]] * w_arr[pa[1]])
        for b, pb in enumerate(reps):
            w_same = w_arr[pb[0]] * w_arr[pb[1]]
            w_flip = 2 * u_arr[pb[0]] * u_arr[pb[1]]
            s = sum(sg * t_entry_int(A, pa, qb) * (w_flip if is_f else w_same) for qb, sg, is_f in orbs[b])
            M[a][b] = la * s
    return W, M


def expand_orb_vec32(g: dict, orb_fn, reps: list[tuple[int, int]], v_blk: list[int]) -> list[list[int]]:
    chi, h_arr = g["chi"], g["h_arr"]
    V = [[0] * chi for _ in range(chi)]
    for a, pa in enumerate(reps):
        val = v_blk[a]
        mult_flip = 1 << (h_arr[pa[0]] + h_arr[pa[1]] + 6)
        for q, sg, is_f in orb_fn(pa):
            V[q[0]][q[1]] += sg * (mult_flip if is_f else 32) * val
    return V


def w_dot2(chi: int, w_arr: list[int], X: list[list[int]], Y: list[list[int]]) -> int:
    return sum(w_arr[i] * w_arr[j] * X[i][j] * Y[i][j] for i in range(chi) for j in range(chi))


def w_res_sq2(chi: int, w_arr: list[int], TV: list[list[int]], V: list[list[int]], mu_n: int, mu_d: int) -> int:
    s = 0
    for i in range(chi):
        wi = w_arr[i]
        for j in range(chi):
            r = mu_d * TV[i][j] - mu_n * V[i][j]
            s += wi * w_arr[j] * r * r
    return s


def check_vec_symm_k4(g: dict, tauS: int, tauG: int, V: list[list[int]]) -> bool:
    chi = g["chi"]
    for i in range(chi):
        fi, hi = g["flip_arr"][i], g["h_arr"][i]
        for j in range(chi):
            fj, hj = g["flip_arr"][j], g["h_arr"][j]
            vij = V[i][j]
            if V[j][i] != tauS * vij:
                return False
            s = hi + hj + 1
            rhs = tauG * pair_sgn_int(g, (i, j)) * vij
            if s >= 0:
                if V[fi][fj] != (1 << s) * rhs:
                    return False
            else:
                if (1 << (-s)) * V[fi][fj] != rhs:
                    return False
    return True


def check_vec_symm_j(g: dict, tauJ: int, V: list[list[int]]) -> bool:
    chi = g["chi"]
    for i in range(chi):
        fi, hi = g["flip_arr"][i], g["h_arr"][i]
        for j in range(chi):
            fj, hj = g["flip_arr"][j], g["h_arr"][j]
            vij = V[i][j]
            s = hi + hj + 1
            rhs = tauJ * pair_sgn_int(g, (i, j)) * vij
            if s >= 0:
                if V[fj][fi] != (1 << s) * rhs:
                    return False
            else:
                if (1 << (-s)) * V[fj][fi] != rhs:
                    return False
    return True


def k4_pred(g: dict, tauS: int, tauG: int, p: tuple[int, int]) -> bool:
    sg = pair_sgn_int(g, p)
    return (
        g["h_arr"][p[0]] == g["h_arr"][p[1]]
        and (sig_pair(p) != p or tauS == 1)
        and (g_pair(g, p) != p or tauG * sg == 1)
        and (j_pair(g, p) != p or tauS * tauG * sg == 1)
    )


def j_pred(g: dict, dh: int, tau: int, p: tuple[int, int]) -> bool:
    return (g["h_arr"][p[0]] - g["h_arr"][p[1]] == dh) and (
        j_pair(g, p) != p or tau * pair_sgn_int(g, p) == 1
    )


def check_orbit_coverage(chi: int, pred, orb_fn, reps: list[tuple[int, int]]) -> bool:
    orbs = []
    for pa in reps:
        if not (0 <= pa[0] < chi and 0 <= pa[1] < chi and pred(pa)):
            return False
        o = orb_fn(pa)
        for q, _, _ in o:
            if not (0 <= q[0] < chi and 0 <= q[1] < chi):
                return False
        orbs.append({q for q, _, _ in o})
    for a in range(len(reps)):
        for b in range(a + 1, len(reps)):
            if orbs[a] & orbs[b]:
                return False
    covered = set().union(*orbs) if orbs else set()
    for i in range(chi):
        for j in range(chi):
            if pred((i, j)) and (i, j) not in covered:
                return False
    return True


def check_block_chol_pair_exact(W, M, has_defl, v_blk, mu_n, mu_d, q_n, q_d, blk) -> tuple[bool, int, int]:
    d = len(W)
    N_blk = sum(W[a] * v_blk[a] * v_blk[a] for a in range(d)) if has_defl else 1
    mu_den = mu_d if has_defl else 1
    sp_n, sp_d = blk["sc_p_num"], blk["sc_p_den"]
    sm_n, sm_d = blk["sc_m_num"], blk["sc_m_den"]
    if not (q_d > 0 and mu_den > 0 and N_blk > 0 and sp_n > 0 and sp_d > 0 and sm_n > 0 and sm_d > 0):
        return False, -1, -1
    denP = sp_d * q_d * mu_den * N_blk
    denM = sm_d * q_d * mu_den * N_blk
    aP = [[0] * d for _ in range(d)]
    aM = [[0] * d for _ in range(d)]
    for a in range(d):
        wa = W[a]
        ua = wa * v_blk[a] if has_defl else 0
        for b in range(d):
            ub = W[b] * v_blk[b] if has_defl else 0
            r1 = q_d * mu_n * ua * ub if has_defl else 0
            baseP = ((q_n * wa if a == b else 0) - q_d * M[a][b]) * mu_den * N_blk
            baseM = ((q_n * wa if a == b else 0) + q_d * M[a][b]) * mu_den * N_blk
            aP[a][b] = round_div(sp_n * (baseP + r1), denP)
            aM[a][b] = round_div(sm_n * (baseM - r1), denM)
    okP, slP = check_chol_fn(d, aP, blk["L_p"], d)
    okM, slM = check_chol_fn(d, aM, blk["L_m"], d)
    return (okP and okM), slP, slM


def verify_wsymm_geom_exact(g: dict) -> None:
    chi, A = g["chi"], g["A"]
    for i in range(chi):
        wi, ui, fi, si, hi = g["w_arr"][i], g["u_arr"][i], g["flip_arr"][i], g["sgn_arr"][i], g["h_arr"][i]
        wfi = g["w_arr"][fi]
        require(wi > 0 and ui > 0 and 0 <= fi < chi and g["flip_arr"][fi] == i, f"geom1 {i}")
        require(si in (1, -1) and g["sgn_arr"][fi] == -si and g["h_arr"][fi] == -(hi + 1) and hi >= -3, f"geom2 {i}")
        require(2 * ui * ui == wi * wfi, f"geom u2 {i}")
        if hi >= 0:
            require(wfi * (1 << (2 * hi + 1)) == wi, f"geom w2+ {i}")
        else:
            require(wi * (1 << (-(2 * hi + 1))) == wfi, f"geom w2- {i}")
    for i in range(chi):
        for j in range(chi):
            wi, wj = g["w_arr"][i], g["w_arr"][j]
            fi, fj = g["flip_arr"][i], g["flip_arr"][j]
            hi, hj = g["h_arr"][i], g["h_arr"][j]
            sij = -(g["sgn_arr"][i] * g["sgn_arr"][fj])
            dh = hi - hj
            a0, a1, a2 = A[0][i][j], A[1][i][j], A[2][i][j]
            f0, f1, f2 = A[0][fi][fj], A[1][fi][fj], A[2][fi][fj]
            require(a1 * wj == wi * A[1][j][i] and a0 * wj == -(wi * A[2][j][i]), f"geom W {i},{j}")
            require((a0 == 0 or hj == hi + 1) and (a1 == 0 or hj == hi) and (a2 == 0 or hj == hi - 1), f"geom U1 {i},{j}")
            if dh >= 0:
                p2 = 1 << dh
                require(sij * p2 * f0 == a2 and sij * p2 * f1 == -a1 and sij * p2 * f2 == a0, f"geom flp+ {i},{j}")
            else:
                p2 = 1 << (-dh)
                require(sij * f0 == p2 * a2 and sij * f1 == -(p2 * a1) and sij * f2 == p2 * a0, f"geom flp- {i},{j}")


def verify_chord_cert_exact(c: dict) -> None:
    mode = c.get("cert_mode", "r0")
    if mode == "r0":
        verify_chord0_cert_exact(c)
        return
    require(mode in ("r1", "r2j"), f"Unknown cert_mode {mode}")
    g = c["geom"]
    chi, A = g["chi"], g["A"]
    verify_wsymm_geom_exact(g)
    r_neg = 1 if mode == "r1" else 2
    ep0_b, ep1_b = c["ep0"]["base"], c["ep1"]["base"]
    require(c["L0"] >= 4 and c["c_den"] > 0 and ep0_b["D_num"] < ep1_b["D_num"], "hdr1")
    require(c["q_den"] > 0 and c["q_num"] > 0 and c["mu0_den"] > 0, "hdr2")
    require(c["eps0_den"] > 0 and c["eps0_num"] >= 0 and c["F2_den"] > 0 and c["F2_num"] >= 0, "hdr3")
    require(c["mut_den"] > 0 and c["epst_den"] > 0 and c["epst_num"] >= 0, "hdr4")
    require(c["q_num"] * c["mu0_den"] < c["mu0_num"] * c["q_den"], "q < mu0")
    require(c["mut_num"] * c["q_den"] < -(c["q_num"] * c["mut_den"]), "mut < -q")
    require(c["eps0_num"] * c["mu0_den"] * c["q_den"] < (c["mu0_num"] * c["q_den"] - c["q_num"] * c["mu0_den"]) * c["eps0_den"], "eps0 < gap")
    require(c["epst_num"] * c["mut_den"] * c["q_den"] < (-(c["mut_num"] * c["q_den"]) - c["q_num"] * c["mut_den"]) * c["epst_den"], "epst < gap")

    P_arr = [[mat_mul_int(chi, A[s], A[t]) for t in range(3)] for s in range(3)]
    require(c["P_arr"] == P_arr, "P_arr")
    reps_0pp = [tuple(p) for p in c["blk_0_pp"]["reps"]]
    V0 = expand_orb_vec32(g, lambda p: k4_orbit_list(g, 1, 1, p), reps_0pp, c["v0_blk"])
    require(c["V0"] == V0, "V0")
    TV0 = apply_T_trans_int(chi, A, V0)
    require(c["TV0"] == TV0, "TV0")
    N0 = w_dot2(chi, g["w_arr"], V0, V0)
    require(N0 > 0 and check_vec_symm_k4(g, 1, 1, V0), "V0 symm")

    if mode == "r1":
        defl_blk_name = "blk_0_pm"
        defl_orb = lambda p: k4_orbit_list(g, 1, -1, p)
        reps_neg = [tuple(p) for p in c["blk_0_pm"]["reps"]]
        Vneg = expand_orb_vec32(g, defl_orb, reps_neg, c["vneg_blk"])
        require(c["Vneg"] == Vneg and check_vec_symm_k4(g, 1, -1, Vneg), "V1 symm")
    else:
        defl_blk_name = "blk_2_m"
        defl_orb = lambda p: j_orbit_list(g, -1, p)
        reps_neg = [tuple(p) for p in c["blk_2_m"]["reps"]]
        Vneg = expand_orb_vec32(g, defl_orb, reps_neg, c["vneg_blk"])
        require(c["Vneg"] == Vneg and check_vec_symm_j(g, -1, Vneg), "V2 symm")
    TVneg = apply_T_trans_int(chi, A, Vneg)
    require(c["TVneg"] == TVneg, "TVneg")
    Nneg = w_dot2(chi, g["w_arr"], Vneg, Vneg)
    require(Nneg > 0, "Nneg > 0")

    rayT0 = w_dot2(chi, g["w_arr"], V0, TV0)
    res0 = w_res_sq2(chi, g["w_arr"], TV0, V0, c["mu0_num"], c["mu0_den"])
    resneg = w_res_sq2(chi, g["w_arr"], TVneg, Vneg, c["mut_num"], c["mut_den"])
    require(c["mu0_num"] * N0 <= c["mu0_den"] * rayT0, "rayT0")
    require(res0 * c["eps0_den"] ** 2 <= N0 * c["mu0_den"] ** 2 * c["eps0_num"] ** 2, "res0")
    require(r_neg * resneg * c["epst_den"] ** 2 <= Nneg * c["mut_den"] ** 2 * c["epst_num"] ** 2, "resneg")

    qQ = F(c["q_num"], c["q_den"])
    mu0Q = F(c["mu0_num"], c["mu0_den"])
    eps0Q = F(c["eps0_num"], c["eps0_den"])
    mutQ = F(c["mut_num"], c["mut_den"])
    epstQ = F(c["epst_num"], c["epst_den"])
    F2Q = F(c["F2_num"], c["F2_den"])
    require(F(trace_T2_int(chi, A)) - mu0Q ** 2 - r_neg * ((-mutQ) - epstQ) ** 2 <= F2Q, "F2")
    d0Q = eps0Q / (mu0Q - qQ)
    dtQ = epstQ / ((-mutQ) - epstQ - qQ)

    for tag in ("ep0", "ep1"):
        ep_wrap = c[tag]
        ep = ep_wrap["base"]
        require(ep["b0_den"] > 0 and ep["b0_num"] > 0 and ep["b0eff_den"] > 0 and ep["b0eff_num"] > 0, f"{tag} pos")
        require(ep["normBv0_den"] > 0 and ep["normBv0_num"] >= 0, f"{tag} nbv pos")
        require(ep_wrap["bt_den"] > 0 and ep_wrap["bt_num"] >= 0, f"{tag} bt pos")
        require(check_CB_factorized(chi, A, ep["D_num"], ep["a_num"], c["c_den"], ep["p_arr"], ep["m2n_arr"], ep["CB_num"], ep["CB_den"]), f"{tag} CB")
        BV0 = apply_B_trans_from_P(chi, P_arr, ep["D_num"], ep["a_num"], c["c_den"], V0)
        BVneg = apply_B_trans_from_P(chi, P_arr, ep["D_num"], ep["a_num"], c["c_den"], Vneg)
        require(ep["BV0"] == BV0 and ep_wrap["BV_neg"] == BVneg, f"{tag} BV0/BVneg")
        rayB0 = w_dot2(chi, g["w_arr"], V0, BV0)
        rayBneg = w_dot2(chi, g["w_arr"], Vneg, BVneg)
        nbvSq = w_dot2(chi, g["w_arr"], BV0, BV0)
        require(ep["b0_den"] * rayB0 <= -(2 * c["c_den"] * ep["b0_num"] * N0), f"{tag} rayB0")
        require(ep_wrap["bt_den"] * rayBneg <= -(2 * c["c_den"] * ep_wrap["bt_num"] * Nneg), f"{tag} rayBneg")
        require(nbvSq * ep["normBv0_den"] ** 2 <= 4 * c["c_den"] ** 2 * N0 * ep["normBv0_num"] ** 2, f"{tag} nbvSq")
        b0Q = F(ep["b0_num"], ep["b0_den"])
        b0eQ = F(ep["b0eff_num"], ep["b0eff_den"])
        btQ = F(ep_wrap["bt_num"], ep_wrap["bt_den"])
        nBvQ = F(ep["normBv0_num"], ep["normBv0_den"])
        CBQ = F(ep["CB_num"], ep["CB_den"])
        require(2 * d0Q * nBvQ + d0Q ** 2 * (CBQ + b0Q) <= b0Q - b0eQ, f"{tag} pert0")
        require((1 - dtQ ** 2) * (-btQ) + (2 * dtQ + dtQ ** 2) * CBQ <= 0, f"{tag} pertt")
        require(CBQ * F2Q * (qQ ** (c["L0"] - 4)) <= b0eQ * (mu0Q ** (c["L0"] - 2)), f"{tag} env")

    blk_specs = [
        ("blk_0_pp", lambda p: k4_pred(g, 1, 1, p), lambda p: k4_orbit_list(g, 1, 1, p)),
        ("blk_0_pm", lambda p: k4_pred(g, 1, -1, p), lambda p: k4_orbit_list(g, 1, -1, p)),
        ("blk_0_mp", lambda p: k4_pred(g, -1, 1, p), lambda p: k4_orbit_list(g, -1, 1, p)),
        ("blk_0_mm", lambda p: k4_pred(g, -1, -1, p), lambda p: k4_orbit_list(g, -1, -1, p)),
        ("blk_2_p",  lambda p: j_pred(g, 1, 1, p), lambda p: j_orbit_list(g, 1, p)),
        ("blk_2_m",  lambda p: j_pred(g, 1, -1, p), lambda p: j_orbit_list(g, -1, p)),
        ("blk_4_p",  lambda p: j_pred(g, 2, 1, p), lambda p: j_orbit_list(g, 1, p)),
        ("blk_4_m",  lambda p: j_pred(g, 2, -1, p), lambda p: j_orbit_list(g, -1, p)),
        ("blk_6_raw", lambda p: g["h_arr"][p[0]] - g["h_arr"][p[1]] >= 3, lambda p: [(p, 1, False)]),
    ]
    for name, pred, orb in blk_specs:
        blk = c[name]
        reps = [tuple(p) for p in blk["reps"]]
        require(check_orbit_coverage(chi, pred, orb, reps), f"{name} cov")
        W, M = build_orb_W_M_exact(g, orb, reps)
        if name == "blk_0_pp":
            ok, slP, slM = check_block_chol_pair_exact(W, M, True, c["v0_blk"], c["mu0_num"], c["mu0_den"], c["q_num"], c["q_den"], blk)
            require(ok, f"{name} chol slP={slP} slM={slM}")
        elif name == defl_blk_name:
            ok, slP, slM = check_block_chol_pair_exact(W, M, True, c["vneg_blk"], c["mut_num"], c["mut_den"], c["q_num"], c["q_den"], blk)
            require(ok, f"{name} defl chol slP={slP} slM={slM}")
        elif name == "blk_6_raw" or blk["kind"] == "pos":
            require(check_pos_vec_fn(len(reps), M, W, blk["u_vec"], c["q_num"], c["q_den"]), f"{name} pos")
        else:
            ok, slP, slM = check_block_chol_pair_exact(W, M, False, [], 0, 1, c["q_num"], c["q_den"], blk)
            require(ok, f"{name} chol slP={slP} slM={slM}")


def verify_chord0_cert_exact(c: dict) -> None:
    g = c["geom"]
    chi, A = g["chi"], g["A"]
    verify_wsymm_geom_exact(g)
    require(c["L0"] >= 4 and c["c_den"] > 0 and c["ep0"]["D_num"] < c["ep1"]["D_num"], "hdr1")
    require(c["q_den"] > 0 and c["q_num"] > 0 and c["mu0_den"] > 0, "hdr2")
    require(c["eps0_den"] > 0 and c["eps0_num"] >= 0 and c["F2_den"] > 0 and c["F2_num"] >= 0, "hdr3")
    require(c["q_num"] * c["mu0_den"] < c["mu0_num"] * c["q_den"], "q < mu0")
    require(
        c["eps0_num"] * c["mu0_den"] * c["q_den"]
        < (c["mu0_num"] * c["q_den"] - c["q_num"] * c["mu0_den"]) * c["eps0_den"],
        "eps0 < gap",
    )
    P_arr = [[mat_mul_int(chi, A[s], A[t]) for t in range(3)] for s in range(3)]
    require(c["P_arr"] == P_arr, "P_arr")
    reps_0pp = [tuple(p) for p in c["blk_0_pp"]["reps"]]
    V0 = expand_orb_vec32(g, lambda p: k4_orbit_list(g, 1, 1, p), reps_0pp, c["v0_blk"])
    require(c["V0"] == V0, "V0")
    TV0 = apply_T_trans_int(chi, A, V0)
    require(c["TV0"] == TV0, "TV0")
    N0 = w_dot2(chi, g["w_arr"], V0, V0)
    require(N0 > 0 and check_vec_symm_k4(g, 1, 1, V0), "V0 symm")
    rayT0 = w_dot2(chi, g["w_arr"], V0, TV0)
    res0 = w_res_sq2(chi, g["w_arr"], TV0, V0, c["mu0_num"], c["mu0_den"])
    require(c["mu0_num"] * N0 <= c["mu0_den"] * rayT0, "rayT0")
    require(res0 * c["eps0_den"] ** 2 <= N0 * c["mu0_den"] ** 2 * c["eps0_num"] ** 2, "res0")
    qQ = F(c["q_num"], c["q_den"])
    mu0Q = F(c["mu0_num"], c["mu0_den"])
    eps0Q = F(c["eps0_num"], c["eps0_den"])
    F2Q = F(c["F2_num"], c["F2_den"])
    require(F(trace_T2_int(chi, A)) - mu0Q ** 2 <= F2Q, "F2")
    d0Q = eps0Q / (mu0Q - qQ)

    for tag in ("ep0", "ep1"):
        ep = c[tag]
        require(ep["b0_den"] > 0 and ep["b0_num"] > 0 and ep["b0eff_den"] > 0 and ep["b0eff_num"] > 0, f"{tag} pos")
        require(ep["normBv0_den"] > 0 and ep["normBv0_num"] >= 0, f"{tag} nbv pos")
        require(check_CB_factorized(chi, A, ep["D_num"], ep["a_num"], c["c_den"], ep["p_arr"], ep["m2n_arr"], ep["CB_num"], ep["CB_den"]), f"{tag} CB")
        BV0 = apply_B_trans_from_P(chi, P_arr, ep["D_num"], ep["a_num"], c["c_den"], V0)
        require(ep["BV0"] == BV0, f"{tag} BV0")
        rayB0 = w_dot2(chi, g["w_arr"], V0, BV0)
        nbvSq = w_dot2(chi, g["w_arr"], BV0, BV0)
        require(ep["b0_den"] * rayB0 <= -(2 * c["c_den"] * ep["b0_num"] * N0), f"{tag} rayB0")
        require(nbvSq * ep["normBv0_den"] ** 2 <= 4 * c["c_den"] ** 2 * N0 * ep["normBv0_num"] ** 2, f"{tag} nbvSq")
        b0Q = F(ep["b0_num"], ep["b0_den"])
        b0eQ = F(ep["b0eff_num"], ep["b0eff_den"])
        nBvQ = F(ep["normBv0_num"], ep["normBv0_den"])
        CBQ = F(ep["CB_num"], ep["CB_den"])
        require(2 * d0Q * nBvQ + d0Q ** 2 * (CBQ + b0Q) <= b0Q - b0eQ, f"{tag} pert0")
        require(CBQ * F2Q * (qQ ** (c["L0"] - 4)) <= b0eQ * (mu0Q ** (c["L0"] - 2)), f"{tag} env")

    # Blocks
    blk_specs = [
        ("blk_0_pp", True,  lambda p: k4_pred(g, 1, 1, p), lambda p: k4_orbit_list(g, 1, 1, p)),
        ("blk_0_pm", False, lambda p: k4_pred(g, 1, -1, p), lambda p: k4_orbit_list(g, 1, -1, p)),
        ("blk_0_mp", False, lambda p: k4_pred(g, -1, 1, p), lambda p: k4_orbit_list(g, -1, 1, p)),
        ("blk_0_mm", False, lambda p: k4_pred(g, -1, -1, p), lambda p: k4_orbit_list(g, -1, -1, p)),
        ("blk_2_p",  False, lambda p: j_pred(g, 1, 1, p), lambda p: j_orbit_list(g, 1, p)),
        ("blk_2_m",  False, lambda p: j_pred(g, 1, -1, p), lambda p: j_orbit_list(g, -1, p)),
        ("blk_4_p",  False, lambda p: j_pred(g, 2, 1, p), lambda p: j_orbit_list(g, 1, p)),
        ("blk_4_m",  False, lambda p: j_pred(g, 2, -1, p), lambda p: j_orbit_list(g, -1, p)),
        ("blk_6_raw", False, lambda p: g["h_arr"][p[0]] - g["h_arr"][p[1]] >= 3, lambda p: [(p, 1, False)]),
    ]
    for name, has_d, pred, orb in blk_specs:
        blk = c[name]
        reps = [tuple(p) for p in blk["reps"]]
        require(check_orbit_coverage(chi, pred, orb, reps), f"{name} cov")
        W, M = build_orb_W_M_exact(g, orb, reps)
        kind = "chol" if name == "blk_0_pp" else ("pos" if name == "blk_6_raw" else blk["kind"])
        if kind == "chol":
            ok, slP, slM = check_block_chol_pair_exact(
                W, M, has_d, c["v0_blk"] if has_d else [], c["mu0_num"] if has_d else 0, c["mu0_den"] if has_d else 1,
                c["q_num"], c["q_den"], blk
            )
            require(ok, f"{name} chol slP={slP} slM={slM}")
        else:
            require(check_pos_vec_fn(len(reps), M, W, blk["u_vec"], c["q_num"], c["q_den"]), f"{name} pos")


# ==============================================================================
# 2. Synthesizer (NumPy / SciPy)
# ==============================================================================

def convert_wsymm_I_to_pow2_gauge(A_sym: list[list[list[int]]], h_arr: list[int], flip_arr: list[int], sgn_arr: list[int]) -> dict:
    """Exact gauge transform from W = I to w_i = 2^(h_i + 3), u_i = 4:
       A_raw[0] = As[0]
       A_raw[1] = round_symm(sqrt(2) * As[1])
       A_raw[2] = -2 * As[0]^T
    Satisfies checkWSymmGeom 100% identically in Z!
    """
    chi = len(h_arr)
    w_arr = [1 << (h + 3) for h in h_arr]
    u_arr = [4] * chi
    A0 = [[int(A_sym[0][i][j]) for j in range(chi)] for i in range(chi)]
    A2 = [[-2 * A0[j][i] for j in range(chi)] for i in range(chi)]
    sq2 = math.sqrt(2.0)
    A1 = [[0] * chi for _ in range(chi)]
    for i in range(chi):
        for j in range(i, chi):
            if h_arr[i] == h_arr[j] and h_arr[i] >= 0:
                val = int(round(sq2 * A_sym[1][i][j]))
                A1[i][j] = val
                A1[j][i] = val
                fi, fj = flip_arr[i], flip_arr[j]
                sg = -(sgn_arr[i] * sgn_arr[j])
                A1[fi][fj] = sg * val
                A1[fj][fi] = sg * val
    g = {
        "chi": chi,
        "A": [A0, A1, A2],
        "w_arr": w_arr,
        "u_arr": u_arr,
        "flip_arr": list(flip_arr),
        "sgn_arr": list(sgn_arr),
        "h_arr": list(h_arr),
    }
    verify_wsymm_geom_exact(g)
    return g


def compute_cb_witness(chi, A, D_num, a_num, c_den):
    import numpy as np
    M_abs = sum(np.abs(np.array(A[s], dtype=float)) for s in range(3))
    w_ev, v_ev = np.linalg.eig(M_abs)
    p_f = np.abs(np.real(v_ev[:, int(np.argmax(np.real(w_ev)))]))
    p_f = np.maximum(p_f, 1e-12)
    p_arr = [max(1, int(round(float(x / np.min(p_f)) * 1000))) for x in p_f]
    m2n_arr = [[0] * 3 for _ in range(3)]
    for s in range(3):
        for t in range(3):
            Pst = mat_mul_int(chi, A[s], A[t])
            mx = max(F(sum(abs(Pst[i][j]) * p_arr[j] for j in range(chi)), p_arr[i]) for i in range(chi))
            m2n_arr[s][t] = int(-(-mx.numerator // mx.denominator))
    m_sz = [1, 0, -1]
    cb_diag = sum(
        abs(2 * c_den * (m_sz[s] * m_sz[t]) + D_num * (m_sz[s] ** 2 + m_sz[t] ** 2) + 2 * a_num)
        * (m2n_arr[s][t] ** 2)
        for s in range(3) for t in range(3)
    )
    cb_off = 2 * (
        m2n_arr[0][1] * m2n_arr[1][0]
        + m2n_arr[1][2] * m2n_arr[2][1]
        + m2n_arr[0][2] * m2n_arr[1][1]
        + m2n_arr[1][1] * m2n_arr[2][0]
    )
    cb_exact = F(cb_diag + 2 * c_den * cb_off, 2 * c_den)
    cb_int = int(-(-cb_exact.numerator // cb_exact.denominator))
    require(check_CB_factorized(chi, A, D_num, a_num, c_den, p_arr, m2n_arr, cb_int, 1), "CB witness")
    return p_arr, m2n_arr, cb_int, 1


def try_pos_vec_witness(W, M, q_num, q_den) -> list[int] | None:
    import numpy as np
    d = len(W)
    Wf = np.array(W, dtype=float)
    Mf = np.abs(np.array(M, dtype=float))
    P = Mf / Wf[:, None]
    u = np.ones(d, dtype=float) / math.sqrt(d)
    shift = 0.05 * (q_num / q_den)
    Ps = P + shift * np.eye(d)
    for _ in range(400):
        u2 = Ps @ u
        u2 = np.maximum(u2, 1e-18)
        u = u2 / np.linalg.norm(u2)
    for scale in (10**3, 10**4, 10**5, 10**6):
        u_int = [max(1, int(round(float(x / np.min(u)) * scale))) for x in u]
        if check_pos_vec_fn(d, M, W, u_int, q_num, q_den):
            return u_int
    return None


def find_chol_side(d, W, exact_num, base_den):
    import numpy as np
    from scipy.linalg import cholesky, eigh
    Mf = np.array([[exact_num[i][j] / base_den for j in range(d)] for i in range(d)], dtype=np.float64)
    Mf = 0.5 * (Mf + Mf.T)
    Wf = np.array(W, dtype=np.float64)
    inv_sq = 1.0 / np.sqrt(Wf)
    S_gen = (inv_sq[:, None] * Mf) * inv_sq[None, :]
    lam_min_gen = float(np.min(eigh(S_gen, eigvals_only=True)))
    require(lam_min_gen > 0, f"Matrix not PD: lam_min_gen={lam_min_gen}")
    scales = [
        (1, 10**8), (1, 10**7), (1, 10**6), (1, 10**5), (1, 10**4), (1, 10**3), (1, 10**2), (1, 10),
        (1, 1), (10, 1), (10**2, 1), (10**3, 1), (10**4, 1), (10**5, 1), (10**6, 1), (10**7, 1), (10**8, 1),
    ]
    for sc_n, sc_d in scales:
        sc = sc_n / sc_d
        if sc * lam_min_gen * float(np.min(Wf)) < 2.5 * d:
            continue
        den = sc_d * base_den
        A_int = [[round_div(sc_n * exact_num[i][j], den) for j in range(d)] for i in range(d)]
        Af = np.array(A_int, dtype=np.float64)
        for theta in (0.5, 0.35, 0.65, 0.2, 0.0):
            try:
                target = Af - (theta * sc * lam_min_gen) * np.diag(Wf) if theta > 0 else Af
                Lf = cholesky(target, lower=True)
            except Exception:
                continue
            L_int = [[int(round(Lf[i, j])) if j <= i else 0 for j in range(i + 1)] for i in range(d)]
            ok, _ = check_chol_fn(d, A_int, L_int, d)
            if ok:
                return sc_n, sc_d, L_int
    raise RuntimeError(f"Failed Cholesky for d={d}, lam_min_gen={lam_min_gen}")


def build_chol_pair_dict(W, M, has_defl, v_blk, mu_n, mu_d, q_n, q_d, reps):
    d = len(W)
    N_blk = sum(W[a] * v_blk[a] * v_blk[a] for a in range(d)) if has_defl else 1
    mu_den = mu_d if has_defl else 1
    base_den = q_d * mu_den * N_blk
    numP = [[0] * d for _ in range(d)]
    numM = [[0] * d for _ in range(d)]
    for a in range(d):
        wa = W[a]
        ua = wa * v_blk[a] if has_defl else 0
        for b in range(d):
            ub = W[b] * v_blk[b] if has_defl else 0
            r1 = q_d * mu_n * ua * ub if has_defl else 0
            baseP = ((q_n * wa if a == b else 0) - q_d * M[a][b]) * mu_den * N_blk
            baseM = ((q_n * wa if a == b else 0) + q_d * M[a][b]) * mu_den * N_blk
            numP[a][b] = baseP + r1
            numM[a][b] = baseM - r1
    sp_n, sp_d, Lp = find_chol_side(d, W, numP, base_den)
    sm_n, sm_d, Lm = find_chol_side(d, W, numM, base_den)
    blk = {
        "kind": "chol",
        "reps": [list(p) for p in reps],
        "sc_p_num": sp_n, "sc_p_den": sp_d,
        "sc_m_num": sm_n, "sc_m_den": sm_d,
        "L_p": Lp, "L_m": Lm,
    }
    ok, slP, slM = check_block_chol_pair_exact(W, M, has_defl, v_blk, mu_n, mu_d, q_n, q_d, blk)
    require(ok, f"chol selfcheck slP={slP} slM={slM}")
    return blk


def synthesize_one_chord(chord_entry: dict, L0: int = 112, c_den: int = 10**6) -> dict:
    import numpy as np
    from scipy.linalg import eigh

    c_idx = int(chord_entry["chord_idx"])
    g = convert_wsymm_I_to_pow2_gauge(
        chord_entry["A_int"], chord_entry["h_arr"], chord_entry["flip_arr"], chord_entry["sgn_arr"]
    )
    chi, A = g["chi"], g["A"]
    D0 = F(str(chord_entry["k0"]))
    D1 = F(str(chord_entry["k1"]))
    D0_num = int(D0 * c_den)
    D1_num = int(D1 * c_den)
    require(F(D0_num, c_den) == D0 and F(D1_num, c_den) == D1, f"D0/D1 exact in c_den={c_den}")

    def build_reps(pred, orb_fn):
        seen, reps = set(), []
        for i in range(chi):
            for j in range(chi):
                p = (i, j)
                if pred(p) and p not in seen:
                    reps.append(p)
                    for q, _, _ in orb_fn(p):
                        seen.add(q)
        return reps

    reps_map = {
        "blk_0_pp": (lambda p: k4_pred(g, 1, 1, p), lambda p: k4_orbit_list(g, 1, 1, p)),
        "blk_0_pm": (lambda p: k4_pred(g, 1, -1, p), lambda p: k4_orbit_list(g, 1, -1, p)),
        "blk_0_mp": (lambda p: k4_pred(g, -1, 1, p), lambda p: k4_orbit_list(g, -1, 1, p)),
        "blk_0_mm": (lambda p: k4_pred(g, -1, -1, p), lambda p: k4_orbit_list(g, -1, -1, p)),
        "blk_2_p":  (lambda p: j_pred(g, 1, 1, p), lambda p: j_orbit_list(g, 1, p)),
        "blk_2_m":  (lambda p: j_pred(g, 1, -1, p), lambda p: j_orbit_list(g, -1, p)),
        "blk_4_p":  (lambda p: j_pred(g, 2, 1, p), lambda p: j_orbit_list(g, 1, p)),
        "blk_4_m":  (lambda p: j_pred(g, 2, -1, p), lambda p: j_orbit_list(g, -1, p)),
        "blk_6_raw": (lambda p: g["h_arr"][p[0]] - g["h_arr"][p[1]] >= 3, lambda p: [(p, 1, False)]),
    }
    reps_dict = {k: build_reps(pr, ob) for k, (pr, ob) in reps_map.items()}
    wm_dict = {k: build_orb_W_M_exact(g, reps_map[k][1], reps_dict[k]) for k in reps_map}

    # Find dominant singlet eigenpair (lam0, v0_blk) in 0pp and subdominant spectrum across ALL blocks!
    lam0_f = 0.0
    v0_blk = []
    block_spec = {}
    for k in reps_map:
        W, M = wm_dict[k]
        Wf = np.array(W, dtype=float)
        Mf = np.array(M, dtype=float)
        inv_sq = 1.0 / np.sqrt(Wf)
        Sb = (inv_sq[:, None] * Mf) * inv_sq[None, :]
        evs, vecs = eigh(Sb)
        block_spec[k] = (evs, vecs, inv_sq)
        if k == "blk_0_pp":
            lam0_f = float(evs[-1])
            y = vecs[:, -1] * inv_sq
            y = y / float(np.max(np.abs(y)))
            v0_blk = [int(round(float(val) * 10**10)) for val in y]

    # Auto-detect whether r0 suffices or if r1 (0pm) / r2j (2m) deflation is needed!
    max_sub_r0 = 0.0
    worst_blk = ""
    for k, (evs, _, _) in block_spec.items():
        cand = [abs(float(e)) for e in (evs[:-1] if k == "blk_0_pp" else evs)]
        if cand and max(cand) > max_sub_r0:
            max_sub_r0 = max(cand)
            worst_blk = k

    if max_sub_r0 / lam0_f <= 0.845:
        cert_mode = "r0"
        defl_blk = None
    elif worst_blk == "blk_0_pm":
        cert_mode = "r1"
        defl_blk = "blk_0_pm"
    elif worst_blk == "blk_2_m":
        cert_mode = "r2j"
        defl_blk = "blk_2_m"
    else:
        cert_mode = "r0"
        defl_blk = None

    V0 = expand_orb_vec32(g, reps_map["blk_0_pp"][1], reps_dict["blk_0_pp"], v0_blk)
    TV0 = apply_T_trans_int(chi, A, V0)
    N0 = w_dot2(chi, g["w_arr"], V0, V0)
    rayT0 = w_dot2(chi, g["w_arr"], V0, TV0)
    P_arr = [[mat_mul_int(chi, A[s], A[t]) for t in range(3)] for s in range(3)]

    mu0_den = 10**4
    mu0_num = int(F(rayT0, N0) * mu0_den)
    require(mu0_num * N0 <= mu0_den * rayT0, "mu0 floor")
    mu0Q = F(mu0_num, mu0_den)

    if cert_mode == "r0":
        max_sub_abs = max_sub_r0
        q_slack = 0.0020 if (max_sub_abs / lam0_f > 0.855) else 0.0035
        q_den = 1
        q_num = int(math.ceil(max_sub_abs + q_slack * lam0_f))
        qQ = F(q_num, q_den)

        res0 = w_res_sq2(chi, g["w_arr"], TV0, V0, mu0_num, mu0_den)
        eps0_f = math.sqrt(float(F(res0, N0 * mu0_den * mu0_den)))
        eps0_den = 10**3
        eps0_num = int(math.ceil(eps0_f * eps0_den)) + 1
        while res0 * eps0_den * eps0_den > N0 * mu0_den * mu0_den * eps0_num * eps0_num:
            eps0_num += 1
        eps0Q = F(eps0_num, eps0_den)

        F2_exact = F(trace_T2_int(chi, A)) - mu0Q ** 2
        F2_den = 1
        F2_num = int(-(-F2_exact.numerator // F2_exact.denominator)) + 1
        F2Q = F(F2_num, F2_den)
        d0Q = eps0Q / (mu0Q - qQ)

        def build_endpoint(D_num: int):
            BV0_0 = apply_B_trans_from_P(chi, P_arr, D_num, 0, c_den, V0)
            rayB_0 = w_dot2(chi, g["w_arr"], V0, BV0_0)
            e_inf = float(F(rayB_0, 2 * c_den * N0)) / (float(mu0Q) ** 2)
            for extra_u in (1, 2, 4, 6, 10, 15, 22, 35, 55, 80):
                a_num = int(math.floor((-e_inf) * c_den)) - extra_u
                p_arr, m2n_arr, CB_num, CB_den = compute_cb_witness(chi, A, D_num, a_num, c_den)
                BV0 = apply_B_trans_from_P(chi, P_arr, D_num, a_num, c_den, V0)
                rayB0 = w_dot2(chi, g["w_arr"], V0, BV0)
                if rayB0 >= 0:
                    continue
                b0_exact = F(-rayB0, 2 * c_den * N0)
                b0_den = 10**4
                b0_num = int(b0_exact * b0_den)
                if b0_num <= 0:
                    continue
                nbvSq = w_dot2(chi, g["w_arr"], BV0, BV0)
                nbv_f = math.sqrt(float(F(nbvSq, 4 * c_den * c_den * N0)))
                nbv_den = 10**2
                nbv_num = int(math.ceil(nbv_f * nbv_den)) + 1
                while nbvSq * nbv_den * nbv_den > 4 * c_den * c_den * N0 * nbv_num * nbv_num:
                    nbv_num += 1
                b0Q = F(b0_num, b0_den)
                nBvQ = F(nbv_num, nbv_den)
                CBQ = F(CB_num, CB_den)
                loss = 2 * d0Q * nBvQ + d0Q * d0Q * (CBQ + b0Q)
                b0e_exact = b0Q - loss
                if b0e_exact <= 0:
                    continue
                b0eff_den = 10**4
                b0eff_num = int(b0e_exact * b0eff_den)
                if b0eff_num <= 0:
                    continue
                b0eQ = F(b0eff_num, b0eff_den)
                if CBQ * F2Q * (qQ ** (L0 - 4)) <= b0eQ * (mu0Q ** (L0 - 2)):
                    return {
                        "D_num": D_num, "a_num": a_num,
                        "p_arr": p_arr, "m2n_arr": m2n_arr,
                        "CB_num": CB_num, "CB_den": CB_den,
                        "b0_num": b0_num, "b0_den": b0_den,
                        "b0eff_num": b0eff_num, "b0eff_den": b0eff_den,
                        "normBv0_num": nbv_num, "normBv0_den": nbv_den,
                        "BV0": BV0,
                        "e_inf": e_inf, "extra_u": extra_u,
                    }
            raise RuntimeError(f"Chord {c_idx} D_num={D_num}: failed to close endpoint envelope!")

        ep0 = build_endpoint(D0_num)
        ep1 = build_endpoint(D1_num)

        blocks = {}
        blocks["blk_0_pp"] = build_chol_pair_dict(
            *wm_dict["blk_0_pp"], True, v0_blk, mu0_num, mu0_den, q_num, q_den, reps_dict["blk_0_pp"]
        )
        n_pos = 0
        for k in ("blk_0_pm", "blk_0_mp", "blk_0_mm", "blk_2_p", "blk_2_m", "blk_4_p", "blk_4_m"):
            W, M = wm_dict[k]
            u_vec = try_pos_vec_witness(W, M, q_num, q_den)
            if u_vec is not None:
                blocks[k] = {"kind": "pos", "reps": [list(p) for p in reps_dict[k]], "u_vec": u_vec}
                n_pos += 1
            else:
                blocks[k] = build_chol_pair_dict(W, M, False, [], 0, 1, q_num, q_den, reps_dict[k])
        u6 = try_pos_vec_witness(*wm_dict["blk_6_raw"], q_num, q_den)
        require(u6 is not None, f"Chord {c_idx}: blk_6_raw posvec failed")
        blocks["blk_6_raw"] = {"kind": "pos", "reps": [list(p) for p in reps_dict["blk_6_raw"]], "u_vec": u6}
        n_pos += 1

        cert = {
            "cert_mode": "r0",
            "chord_idx": c_idx,
            "k0": chord_entry["k0"], "k1": chord_entry["k1"],
            "geom": g,
            "L0": L0, "c_den": c_den,
            "q_num": q_num, "q_den": q_den,
            "mu0_num": mu0_num, "mu0_den": mu0_den,
            "eps0_num": eps0_num, "eps0_den": eps0_den,
            "F2_num": F2_num, "F2_den": F2_den,
            "v0_blk": v0_blk, "P_arr": P_arr, "V0": V0, "TV0": TV0,
            "ep0": ep0, "ep1": ep1,
            "n_pos_blocks": n_pos,
            **blocks,
        }
        verify_chord_cert_exact(cert)
        return cert

    # Deflated mode: r1 (0pm) or r2j (2m)!
    r_neg = 1 if cert_mode == "r1" else 2
    evs_d, vecs_d, inv_d = block_spec[defl_blk]
    require(float(evs_d[0]) < 0, f"Chord {c_idx}: deflated mode in {defl_blk} not negative!")
    y_neg = vecs_d[:, 0] * inv_d
    y_neg = y_neg / float(np.max(np.abs(y_neg)))
    vneg_blk = [int(round(float(val) * 10**10)) for val in y_neg]
    Vneg = expand_orb_vec32(g, reps_map[defl_blk][1], reps_dict[defl_blk], vneg_blk)
    TVneg = apply_T_trans_int(chi, A, Vneg)
    Nneg = w_dot2(chi, g["w_arr"], Vneg, Vneg)
    rayTneg = w_dot2(chi, g["w_arr"], Vneg, TVneg)

    mut_den = 10**4
    mut_num = int(round(float(F(rayTneg, Nneg)) * mut_den))
    mutQ = F(mut_num, mut_den)

    max_sub_defl = 0.0
    for k, (evs, _, _) in block_spec.items():
        if k == "blk_0_pp":
            cand = [abs(float(e)) for e in evs[:-1]]
        elif k == defl_blk:
            cand = [abs(float(e)) for e in evs[1:]]
        else:
            cand = [abs(float(e)) for e in evs]
        if cand:
            max_sub_defl = max(max_sub_defl, max(cand))

    q_den = 1
    q_num = int(math.ceil(max_sub_defl + 0.005 * lam0_f))
    qQ = F(q_num, q_den)
    require(mutQ < -qQ, f"Chord {c_idx}: mutQ={float(mutQ)} not < -qQ={-float(qQ)}")

    res0 = w_res_sq2(chi, g["w_arr"], TV0, V0, mu0_num, mu0_den)
    eps0_f = math.sqrt(float(F(res0, N0 * mu0_den * mu0_den)))
    eps0_den = 10**3
    eps0_num = int(math.ceil(eps0_f * eps0_den)) + 1
    while res0 * eps0_den * eps0_den > N0 * mu0_den * mu0_den * eps0_num * eps0_num:
        eps0_num += 1
    eps0Q = F(eps0_num, eps0_den)

    resneg = w_res_sq2(chi, g["w_arr"], TVneg, Vneg, mut_num, mut_den)
    epst_f = math.sqrt(float(F(r_neg * resneg, Nneg * mut_den * mut_den)))
    epst_den = 10**3
    epst_num = int(math.ceil(epst_f * epst_den)) + 1
    while r_neg * resneg * epst_den * epst_den > Nneg * mut_den * mut_den * epst_num * epst_num:
        epst_num += 1
    epstQ = F(epst_num, epst_den)

    F2_exact = F(trace_T2_int(chi, A)) - mu0Q ** 2 - r_neg * ((-mutQ) - epstQ) ** 2
    F2_den = 1
    F2_num = max(0, int(-(-F2_exact.numerator // F2_exact.denominator)) + 1)
    F2Q = F(F2_num, F2_den)
    d0Q = eps0Q / (mu0Q - qQ)
    dtQ = epstQ / ((-mutQ) - epstQ - qQ)

    def build_endpoint_defl(D_num: int):
        BV0_0 = apply_B_trans_from_P(chi, P_arr, D_num, 0, c_den, V0)
        rayB_0 = w_dot2(chi, g["w_arr"], V0, BV0_0)
        e_inf = float(F(rayB_0, 2 * c_den * N0)) / (float(mu0Q) ** 2)
        for extra_u in (1, 2, 4, 6, 10, 15, 22):
            a_num = int(math.floor((-e_inf) * c_den)) - extra_u
            p_arr, m2n_arr, CB_num, CB_den = compute_cb_witness(chi, A, D_num, a_num, c_den)
            BV0 = apply_B_trans_from_P(chi, P_arr, D_num, a_num, c_den, V0)
            BVneg = apply_B_trans_from_P(chi, P_arr, D_num, a_num, c_den, Vneg)
            rayB0 = w_dot2(chi, g["w_arr"], V0, BV0)
            rayBneg = w_dot2(chi, g["w_arr"], Vneg, BVneg)
            if rayB0 >= 0 or rayBneg >= 0:
                continue
            b0_exact = F(-rayB0, 2 * c_den * N0)
            b0_den = 10**4
            b0_num = int(b0_exact * b0_den)
            bt_exact = F(-rayBneg, 2 * c_den * Nneg)
            bt_den = 10**2
            bt_num = int(bt_exact * bt_den)
            if b0_num <= 0 or bt_num <= 0:
                continue
            nbvSq = w_dot2(chi, g["w_arr"], BV0, BV0)
            nbv_f = math.sqrt(float(F(nbvSq, 4 * c_den * c_den * N0)))
            nbv_den = 10**2
            nbv_num = int(math.ceil(nbv_f * nbv_den)) + 1
            while nbvSq * nbv_den * nbv_den > 4 * c_den * c_den * N0 * nbv_num * nbv_num:
                nbv_num += 1
            b0Q = F(b0_num, b0_den)
            btQ = F(bt_num, bt_den)
            nBvQ = F(nbv_num, nbv_den)
            CBQ = F(CB_num, CB_den)
            if (1 - dtQ ** 2) * (-btQ) + (2 * dtQ + dtQ ** 2) * CBQ > 0:
                continue
            loss = 2 * d0Q * nBvQ + d0Q * d0Q * (CBQ + b0Q)
            b0e_exact = b0Q - loss
            if b0e_exact <= 0:
                continue
            b0eff_den = 10**4
            b0eff_num = int(b0e_exact * b0eff_den)
            if b0eff_num <= 0:
                continue
            b0eQ = F(b0eff_num, b0eff_den)
            if CBQ * F2Q * (qQ ** (L0 - 4)) <= b0eQ * (mu0Q ** (L0 - 2)):
                base = {
                    "D_num": D_num, "a_num": a_num,
                    "p_arr": p_arr, "m2n_arr": m2n_arr,
                    "CB_num": CB_num, "CB_den": CB_den,
                    "b0_num": b0_num, "b0_den": b0_den,
                    "b0eff_num": b0eff_num, "b0eff_den": b0eff_den,
                    "normBv0_num": nbv_num, "normBv0_den": nbv_den,
                    "BV0": BV0,
                    "e_inf": e_inf, "extra_u": extra_u,
                }
                return {"base": base, "BV_neg": BVneg, "bt_num": bt_num, "bt_den": bt_den, "extra_u": extra_u}
        raise RuntimeError(f"Chord {c_idx} ({cert_mode}) D_num={D_num}: failed to close deflated endpoint envelope!")

    ep0 = build_endpoint_defl(D0_num)
    ep1 = build_endpoint_defl(D1_num)

    blocks = {}
    blocks["blk_0_pp"] = build_chol_pair_dict(
        *wm_dict["blk_0_pp"], True, v0_blk, mu0_num, mu0_den, q_num, q_den, reps_dict["blk_0_pp"]
    )
    blocks[defl_blk] = build_chol_pair_dict(
        *wm_dict[defl_blk], True, vneg_blk, mut_num, mut_den, q_num, q_den, reps_dict[defl_blk]
    )
    n_pos = 0
    for k in ("blk_0_pm", "blk_0_mp", "blk_0_mm", "blk_2_p", "blk_2_m", "blk_4_p", "blk_4_m"):
        if k == defl_blk:
            continue
        W, M = wm_dict[k]
        u_vec = try_pos_vec_witness(W, M, q_num, q_den)
        if u_vec is not None:
            blocks[k] = {"kind": "pos", "reps": [list(p) for p in reps_dict[k]], "u_vec": u_vec}
            n_pos += 1
        else:
            blocks[k] = build_chol_pair_dict(W, M, False, [], 0, 1, q_num, q_den, reps_dict[k])
    u6 = try_pos_vec_witness(*wm_dict["blk_6_raw"], q_num, q_den)
    require(u6 is not None, f"Chord {c_idx}: blk_6_raw posvec failed")
    blocks["blk_6_raw"] = {"kind": "pos", "reps": [list(p) for p in reps_dict["blk_6_raw"]], "u_vec": u6}
    n_pos += 1

    cert = {
        "cert_mode": cert_mode,
        "chord_idx": c_idx,
        "k0": chord_entry["k0"], "k1": chord_entry["k1"],
        "geom": g,
        "L0": L0, "c_den": c_den,
        "q_num": q_num, "q_den": q_den,
        "mu0_num": mu0_num, "mu0_den": mu0_den,
        "eps0_num": eps0_num, "eps0_den": eps0_den,
        "mut_num": mut_num, "mut_den": mut_den,
        "epst_num": epst_num, "epst_den": epst_den,
        "F2_num": F2_num, "F2_den": F2_den,
        "v0_blk": v0_blk, "vneg_blk": vneg_blk,
        "P_arr": P_arr, "V0": V0, "TV0": TV0, "Vneg": Vneg, "TVneg": TVneg,
        "ep0": ep0, "ep1": ep1,
        "n_pos_blocks": n_pos,
        **blocks,
    }
    verify_chord_cert_exact(cert)
    return cert


# ==============================================================================
# 3. Deterministic Pure-Kernel Lean 4 Module Emitter
# ==============================================================================

def fmt_int_arr(arr: list[int]) -> str:
    return "#[" + ", ".join(str(x) for x in arr) + "]"


def fmt_pair_arr(arr: list[list[int]]) -> str:
    return "#[" + ", ".join(f"({p[0]}, {p[1]})" for p in arr) + "]"


def fmt_int_arr2(mat: list[list[int]], indent: str = "  ") -> str:
    rows = [f"{indent}  {fmt_int_arr(r)}" for r in mat]
    return "#[\n" + ",\n".join(rows) + f"\n{indent}]"


def emit_row_arr2(name: str, mat: list[list[int]]) -> list[str]:
    out = []
    refs = []
    for i, r in enumerate(mat):
        rname = f"{name}_r{i}"
        refs.append(rname)
        out.append(f"private def {rname} : Array ℤ := {fmt_int_arr(r)}")
    out.append(f"private def {name} : Array (Array ℤ) := #[{', '.join(refs)}]")
    return out


def emit_chol_defs(prefix: str, blk: dict) -> list[str]:
    return [
        *emit_row_arr2(f"{prefix}_Lp", blk["L_p"]),
        *emit_row_arr2(f"{prefix}_Lm", blk["L_m"]),
        f"private def {prefix} : CholBlockCert := {{",
        f"  reps := {fmt_pair_arr(blk['reps'])}",
        f"  sc_p_num := {blk['sc_p_num']}",
        f"  sc_p_den := {blk['sc_p_den']}",
        f"  sc_m_num := {blk['sc_m_num']}",
        f"  sc_m_den := {blk['sc_m_den']}",
        f"  L_p := {prefix}_Lp",
        f"  L_m := {prefix}_Lm",
        "}",
    ]


def emit_undefl_defs(prefix: str, blk: dict) -> list[str]:
    if blk["kind"] == "pos":
        return [
            f"private def {prefix} : UndeflBlockCert := .pos {{",
            f"  reps := {fmt_pair_arr(blk['reps'])}",
            f"  u_vec := {fmt_int_arr(blk['u_vec'])}",
            "}",
        ]
    return [
        *emit_chol_defs(f"{prefix}_c", blk),
        f"private def {prefix} : UndeflBlockCert := .chol {prefix}_c",
    ]


def emit_ep_defs(prefix: str, ep: dict) -> list[str]:
    return [
        *emit_row_arr2(f"{prefix}_BV0", ep["BV0"]),
        f"private def {prefix} : EndpointBCert := {{",
        f"  D_num := {ep['D_num']}",
        f"  a_num := {ep['a_num']}",
        f"  p_arr := {fmt_int_arr(ep['p_arr'])}",
        f"  m2n_arr := {fmt_int_arr2(ep['m2n_arr'], '  ')}",
        f"  CB_num := {ep['CB_num']}",
        f"  CB_den := {ep['CB_den']}",
        f"  b0_num := {ep['b0_num']}",
        f"  b0_den := {ep['b0_den']}",
        f"  b0eff_num := {ep['b0eff_num']}",
        f"  b0eff_den := {ep['b0eff_den']}",
        f"  normBv0_num := {ep['normBv0_num']}",
        f"  normBv0_den := {ep['normBv0_den']}",
        f"  BV0 := {prefix}_BV0",
        "}",
    ]


def emit_ep_bd1_defs(prefix: str, epw: dict) -> list[str]:
    return [
        *emit_ep_defs(f"{prefix}_base", epw["base"]),
        *emit_row_arr2(f"{prefix}_BVneg", epw["BV_neg"]),
        f"private def {prefix} : EndpointBD1Cert := {{",
        f"  base := {prefix}_base",
        f"  BV_neg := {prefix}_BVneg",
        f"  bt_num := {epw['bt_num']}",
        f"  bt_den := {epw['bt_den']}",
        "}",
    ]


def emit_chord_lean(c: dict) -> str:
    mode = c.get("cert_mode", "r0")
    idx = c["chord_idx"]
    tag = f"c{idx:02d}"
    mod = f"Chord_{idx:02d}"
    g = c["geom"]
    ep0_base = c["ep0"] if mode == "r0" else c["ep0"]["base"]
    ep1_base = c["ep1"] if mode == "r0" else c["ep1"]["base"]
    c_den = c["c_den"]
    D0 = F(ep0_base["D_num"], c_den)
    D1 = F(ep1_base["D_num"], c_den)
    a0_e = F(ep0_base["a_num"], c_den)
    a1_e = F(ep1_base["a_num"], c_den)
    a_sl = (a1_e - a0_e) / (D1 - D0)
    a_int = a0_e - a_sl * D0
    require(a_int + a_sl * D0 == a0_e and a_int + a_sl * D1 == a1_e, "exact linear line")

    def fmt_q_real(q: F) -> str:
        if q.denominator == 1:
            return f"({q.numerator} : ℝ)"
        return f"(({q.numerator} : ℝ) / {q.denominator})"

    imp = "import HaldaneMacroBand.MPSChordCert" if mode == "r0" else "import HaldaneMacroBand.MPSChordCertDefl"
    open_extra = "" if mode == "r0" else " HaldaneMacroBand.MPSChordCertDefl"
    lines = [
        imp,
        "",
        "/-!",
        f"# Pure-Kernel Variational MPS Chord Certificate `{mod}` (`D ∈ [{c['k0']}, {c['k1']}]`, mode=`{mode}`, `χ={g['chi']}`)",
        "",
        "Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)",
        "Auto-generated deterministically by `scripts/22_build_mps_chord_certs.py`.",
        "Zero `sorry`, zero `native_decide`, strictly kernel-checked via `decide +kernel`.",
        "-/",
        "",
        f"namespace HaldaneMacroBand.MPSCerts.{mod}",
        "",
        "open PurityBootstrap.Spin1Hamiltonian HaldaneMacroBand.Spin1MPS",
        f"  HaldaneMacroBand.MPSCheckers HaldaneMacroBand.MPSBlockCheckers HaldaneMacroBand.MPSChordCert{open_extra}",
        "",
        *emit_row_arr2(f"{tag}_A0", g["A"][0]),
        *emit_row_arr2(f"{tag}_A1", g["A"][1]),
        *emit_row_arr2(f"{tag}_A2", g["A"][2]),
        f"private def {tag}_geom : WSymmGeom := {{",
        f"  χ := {g['chi']}",
        f"  A := #[{tag}_A0, {tag}_A1, {tag}_A2]",
        f"  w_arr := {fmt_int_arr(g['w_arr'])}",
        f"  u_arr := {fmt_int_arr(g['u_arr'])}",
        f"  flip_arr := {fmt_int_arr(g['flip_arr'])}",
        f"  sgn_arr := {fmt_int_arr(g['sgn_arr'])}",
        f"  h_arr := {fmt_int_arr(g['h_arr'])}",
        "}",
        "",
    ]
    for s in range(3):
        for t in range(3):
            lines.extend(emit_row_arr2(f"{tag}_P{s}{t}", c["P_arr"][s][t]))
    lines.extend([
        f"private def {tag}_P : Array (Array (Array (Array ℤ))) :=",
        f"  #[#[{tag}_P00, {tag}_P01, {tag}_P02], #[{tag}_P10, {tag}_P11, {tag}_P12], #[{tag}_P20, {tag}_P21, {tag}_P22]]",
        *emit_row_arr2(f"{tag}_V0", c["V0"]),
        *emit_row_arr2(f"{tag}_TV0", c["TV0"]),
    ])
    if mode != "r0":
        lines.extend([
            *emit_row_arr2(f"{tag}_Vneg", c["Vneg"]),
            *emit_row_arr2(f"{tag}_TVneg", c["TVneg"]),
            *emit_ep_bd1_defs(f"{tag}_ep0", c["ep0"]),
            *emit_ep_bd1_defs(f"{tag}_ep1", c["ep1"]),
        ])
    else:
        lines.extend([
            *emit_ep_defs(f"{tag}_ep0", c["ep0"]),
            *emit_ep_defs(f"{tag}_ep1", c["ep1"]),
        ])

    lines.extend(emit_chol_defs(f"{tag}_b0pp", c["blk_0_pp"]))
    lines.extend(emit_chol_defs(f"{tag}_b0pm", c["blk_0_pm"]) if mode == "r1" else emit_undefl_defs(f"{tag}_b0pm", c["blk_0_pm"]))
    lines.extend(emit_undefl_defs(f"{tag}_b0mp", c["blk_0_mp"]))
    lines.extend(emit_undefl_defs(f"{tag}_b0mm", c["blk_0_mm"]))
    lines.extend(emit_undefl_defs(f"{tag}_b2p", c["blk_2_p"]))
    lines.extend(emit_chol_defs(f"{tag}_b2m", c["blk_2_m"]) if mode == "r2j" else emit_undefl_defs(f"{tag}_b2m", c["blk_2_m"]))
    lines.extend(emit_undefl_defs(f"{tag}_b4p", c["blk_4_p"]))
    lines.extend(emit_undefl_defs(f"{tag}_b4m", c["blk_4_m"]))
    lines.extend([
        f"private def {tag}_b6 : PosVecBlockCert := {{",
        f"  reps := {fmt_pair_arr(c['blk_6_raw']['reps'])}",
        f"  u_vec := {fmt_int_arr(c['blk_6_raw']['u_vec'])}",
        "}",
        "",
    ])

    if mode == "r0":
        lines.extend([
            f"def {tag}Cert : WSymmChordCert0 := {{",
            f"  geom := {tag}_geom",
            f"  L₀ := {c['L0']}",
            f"  c_den := {c['c_den']}",
            f"  q_num := {c['q_num']}",
            f"  q_den := {c['q_den']}",
            f"  μ0_num := {c['mu0_num']}",
            f"  μ0_den := {c['mu0_den']}",
            f"  ε0_num := {c['eps0_num']}",
            f"  ε0_den := {c['eps0_den']}",
            f"  F2_num := {c['F2_num']}",
            f"  F2_den := {c['F2_den']}",
            f"  v0_blk := {fmt_int_arr(c['v0_blk'])}",
            f"  P_arr := {tag}_P",
            f"  V0 := {tag}_V0",
            f"  TV0 := {tag}_TV0",
            f"  ep0 := {tag}_ep0",
            f"  ep1 := {tag}_ep1",
            f"  blk_0_pp := {tag}_b0pp",
            f"  blk_0_pm := {tag}_b0pm",
            f"  blk_0_mp := {tag}_b0mp",
            f"  blk_0_mm := {tag}_b0mm",
            f"  blk_2_p := {tag}_b2p",
            f"  blk_2_m := {tag}_b2m",
            f"  blk_4_p := {tag}_b4p",
            f"  blk_4_m := {tag}_b4m",
            f"  blk_6_raw := {tag}_b6",
            "}",
            "",
            f"private theorem {tag}_hdr : checkChord0Header {tag}Cert = true := by decide +kernel",
            f"private theorem {tag}_core : checkChord0Core {tag}Cert = true := by decide +kernel",
            f"private theorem {tag}_b0pp_chk :",
            f"    (checkOrbitCoverage {tag}Cert.geom.χ (k4Pred {tag}Cert.geom 1 1) (k4OrbitList {tag}Cert.geom 1 1) {tag}Cert.blk_0_pp.reps &&",
            f"     checkBlockCholPair {tag}Cert.blk_0_pp.reps.size",
            f"       (orbW {tag}Cert.geom (k4OrbitList {tag}Cert.geom 1 1) {tag}Cert.blk_0_pp.reps)",
            f"       (orbM {tag}Cert.geom (k4OrbitList {tag}Cert.geom 1 1) {tag}Cert.blk_0_pp.reps)",
            f"       true {tag}Cert.v0_blk {tag}Cert.μ0_num {tag}Cert.μ0_den {tag}Cert.q_num {tag}Cert.q_den",
            f"       {tag}Cert.blk_0_pp.sc_p_num {tag}Cert.blk_0_pp.sc_p_den {tag}Cert.blk_0_pp.sc_m_num {tag}Cert.blk_0_pp.sc_m_den",
            f"       {tag}Cert.blk_0_pp.L_p {tag}Cert.blk_0_pp.L_m) = true := by decide +kernel",
            f"private theorem {tag}_b0pm_chk : checkK4UndeflBlock {tag}Cert.geom 1 (-1) {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_0_pm = true := by decide +kernel",
            f"private theorem {tag}_b0mp_chk : checkK4UndeflBlock {tag}Cert.geom (-1) 1 {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_0_mp = true := by decide +kernel",
            f"private theorem {tag}_b0mm_chk : checkK4UndeflBlock {tag}Cert.geom (-1) (-1) {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_0_mm = true := by decide +kernel",
            f"private theorem {tag}_b2p_chk  : checkJUndeflBlock {tag}Cert.geom 1 1 {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_2_p = true := by decide +kernel",
            f"private theorem {tag}_b2m_chk  : checkJUndeflBlock {tag}Cert.geom 1 (-1) {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_2_m = true := by decide +kernel",
            f"private theorem {tag}_b4p_chk  : checkJUndeflBlock {tag}Cert.geom 2 1 {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_4_p = true := by decide +kernel",
            f"private theorem {tag}_b4m_chk  : checkJUndeflBlock {tag}Cert.geom 2 (-1) {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_4_m = true := by decide +kernel",
            f"private theorem {tag}_b6_chk :",
            f"    (checkOrbitCoverage {tag}Cert.geom.χ (rawPredC {tag}Cert.geom) (fun p => [(p, 1, false)]) {tag}Cert.blk_6_raw.reps &&",
            f"     checkPosVecFn {tag}Cert.blk_6_raw.reps.size",
            f"       (orbM {tag}Cert.geom (fun p => [(p, 1, false)]) {tag}Cert.blk_6_raw.reps)",
            f"       (orbW {tag}Cert.geom (fun p => [(p, 1, false)]) {tag}Cert.blk_6_raw.reps)",
            f"       {tag}Cert.blk_6_raw.u_vec {tag}Cert.q_num {tag}Cert.q_den) = true := by decide +kernel",
            "",
            f"theorem {tag}Cert_valid : checkWSymmChordCert0 {tag}Cert = true := by",
            f"  unfold checkWSymmChordCert0 checkChord0Blocks",
            f"  simp only [{tag}_hdr, {tag}_core, {tag}_b0pp_chk, {tag}_b0pm_chk, {tag}_b0mp_chk, {tag}_b0mm_chk,",
            f"    {tag}_b2p_chk, {tag}_b2m_chk, {tag}_b4p_chk, {tag}_b4m_chk, {tag}_b6_chk, Bool.and_self]",
        ])
        ep_field = ""
        master_thm = "exists_real_cart_rayleigh_of_wSymmChordCert0"
    elif mode == "r1":
        lines.extend([
            f"def {tag}Cert : WSymmChordCert1 := {{",
            f"  geom := {tag}_geom",
            f"  L₀ := {c['L0']}",
            f"  c_den := {c['c_den']}",
            f"  q_num := {c['q_num']}",
            f"  q_den := {c['q_den']}",
            f"  μ0_num := {c['mu0_num']}",
            f"  μ0_den := {c['mu0_den']}",
            f"  ε0_num := {c['eps0_num']}",
            f"  ε0_den := {c['eps0_den']}",
            f"  μ1_num := {c['mut_num']}",
            f"  μ1_den := {c['mut_den']}",
            f"  ε1_num := {c['epst_num']}",
            f"  ε1_den := {c['epst_den']}",
            f"  F2_num := {c['F2_num']}",
            f"  F2_den := {c['F2_den']}",
            f"  v0_blk := {fmt_int_arr(c['v0_blk'])}",
            f"  v1_blk := {fmt_int_arr(c['vneg_blk'])}",
            f"  P_arr := {tag}_P",
            f"  V0 := {tag}_V0",
            f"  TV0 := {tag}_TV0",
            f"  V1 := {tag}_Vneg",
            f"  TV1 := {tag}_TVneg",
            f"  ep0 := {tag}_ep0",
            f"  ep1 := {tag}_ep1",
            f"  blk_0_pp := {tag}_b0pp",
            f"  blk_0_pm := {tag}_b0pm",
            f"  blk_0_mp := {tag}_b0mp",
            f"  blk_0_mm := {tag}_b0mm",
            f"  blk_2_p := {tag}_b2p",
            f"  blk_2_m := {tag}_b2m",
            f"  blk_4_p := {tag}_b4p",
            f"  blk_4_m := {tag}_b4m",
            f"  blk_6_raw := {tag}_b6",
            "}",
            "",
            f"private theorem {tag}_hdr : checkChord1Header {tag}Cert = true := by decide +kernel",
            f"private theorem {tag}_core_P : checkChord1P {tag}Cert = true := by decide +kernel",
            f"private theorem {tag}_core_vecs : checkChord1Vecs {tag}Cert = true := by decide +kernel",
            f"set_option maxHeartbeats 600000 in",
            f"private theorem {tag}_core_ep0 : checkChord1Ep {tag}Cert {tag}Cert.ep0 = true := by decide +kernel",
            f"set_option maxHeartbeats 600000 in",
            f"private theorem {tag}_core_ep1 : checkChord1Ep {tag}Cert {tag}Cert.ep1 = true := by decide +kernel",
            f"private theorem {tag}_core : checkChord1Core {tag}Cert = true :=",
            f"  checkChord1Core_of_parts {tag}Cert {tag}_core_P {tag}_core_vecs {tag}_core_ep0 {tag}_core_ep1",
            f"private theorem {tag}_b0pp_chk :",
            f"    (checkOrbitCoverage {tag}Cert.geom.χ (k4Pred {tag}Cert.geom 1 1) (k4OrbitList {tag}Cert.geom 1 1) {tag}Cert.blk_0_pp.reps &&",
            f"     checkBlockCholPair {tag}Cert.blk_0_pp.reps.size",
            f"       (orbW {tag}Cert.geom (k4OrbitList {tag}Cert.geom 1 1) {tag}Cert.blk_0_pp.reps)",
            f"       (orbM {tag}Cert.geom (k4OrbitList {tag}Cert.geom 1 1) {tag}Cert.blk_0_pp.reps)",
            f"       true {tag}Cert.v0_blk {tag}Cert.μ0_num {tag}Cert.μ0_den {tag}Cert.q_num {tag}Cert.q_den",
            f"       {tag}Cert.blk_0_pp.sc_p_num {tag}Cert.blk_0_pp.sc_p_den {tag}Cert.blk_0_pp.sc_m_num {tag}Cert.blk_0_pp.sc_m_den",
            f"       {tag}Cert.blk_0_pp.L_p {tag}Cert.blk_0_pp.L_m) = true := by decide +kernel",
            f"private theorem {tag}_b0pm_chk :",
            f"    (checkOrbitCoverage {tag}Cert.geom.χ (k4Pred {tag}Cert.geom 1 (-1)) (k4OrbitList {tag}Cert.geom 1 (-1)) {tag}Cert.blk_0_pm.reps &&",
            f"     checkBlockCholPair {tag}Cert.blk_0_pm.reps.size",
            f"       (orbW {tag}Cert.geom (k4OrbitList {tag}Cert.geom 1 (-1)) {tag}Cert.blk_0_pm.reps)",
            f"       (orbM {tag}Cert.geom (k4OrbitList {tag}Cert.geom 1 (-1)) {tag}Cert.blk_0_pm.reps)",
            f"       true {tag}Cert.v1_blk {tag}Cert.μ1_num {tag}Cert.μ1_den {tag}Cert.q_num {tag}Cert.q_den",
            f"       {tag}Cert.blk_0_pm.sc_p_num {tag}Cert.blk_0_pm.sc_p_den {tag}Cert.blk_0_pm.sc_m_num {tag}Cert.blk_0_pm.sc_m_den",
            f"       {tag}Cert.blk_0_pm.L_p {tag}Cert.blk_0_pm.L_m) = true := by decide +kernel",
            f"private theorem {tag}_b0mp_chk : checkK4UndeflBlock {tag}Cert.geom (-1) 1 {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_0_mp = true := by decide +kernel",
            f"private theorem {tag}_b0mm_chk : checkK4UndeflBlock {tag}Cert.geom (-1) (-1) {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_0_mm = true := by decide +kernel",
            f"private theorem {tag}_b2p_chk  : checkJUndeflBlock {tag}Cert.geom 1 1 {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_2_p = true := by decide +kernel",
            f"private theorem {tag}_b2m_chk  : checkJUndeflBlock {tag}Cert.geom 1 (-1) {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_2_m = true := by decide +kernel",
            f"private theorem {tag}_b4p_chk  : checkJUndeflBlock {tag}Cert.geom 2 1 {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_4_p = true := by decide +kernel",
            f"private theorem {tag}_b4m_chk  : checkJUndeflBlock {tag}Cert.geom 2 (-1) {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_4_m = true := by decide +kernel",
            f"private theorem {tag}_b6_chk :",
            f"    (checkOrbitCoverage {tag}Cert.geom.χ (rawPredC {tag}Cert.geom) (fun p => [(p, 1, false)]) {tag}Cert.blk_6_raw.reps &&",
            f"     checkPosVecFn {tag}Cert.blk_6_raw.reps.size",
            f"       (orbM {tag}Cert.geom (fun p => [(p, 1, false)]) {tag}Cert.blk_6_raw.reps)",
            f"       (orbW {tag}Cert.geom (fun p => [(p, 1, false)]) {tag}Cert.blk_6_raw.reps)",
            f"       {tag}Cert.blk_6_raw.u_vec {tag}Cert.q_num {tag}Cert.q_den) = true := by decide +kernel",
            "",
            f"theorem {tag}Cert_valid : checkWSymmChordCert1 {tag}Cert = true := by",
            f"  unfold checkWSymmChordCert1 checkChord1Blocks",
            f"  simp only [{tag}_hdr, {tag}_core, {tag}_b0pp_chk, {tag}_b0pm_chk, {tag}_b0mp_chk, {tag}_b0mm_chk,",
            f"    {tag}_b2p_chk, {tag}_b2m_chk, {tag}_b4p_chk, {tag}_b4m_chk, {tag}_b6_chk, Bool.and_self]",
        ])
        ep_field = ".base"
        master_thm = "exists_real_cart_rayleigh_of_wSymmChordCert1"
    else:  # r2j
        lines.extend([
            f"def {tag}Cert : WSymmChordCert2J := {{",
            f"  geom := {tag}_geom",
            f"  L₀ := {c['L0']}",
            f"  c_den := {c['c_den']}",
            f"  q_num := {c['q_num']}",
            f"  q_den := {c['q_den']}",
            f"  μ0_num := {c['mu0_num']}",
            f"  μ0_den := {c['mu0_den']}",
            f"  ε0_num := {c['eps0_num']}",
            f"  ε0_den := {c['eps0_den']}",
            f"  μ2_num := {c['mut_num']}",
            f"  μ2_den := {c['mut_den']}",
            f"  εt_num := {c['epst_num']}",
            f"  εt_den := {c['epst_den']}",
            f"  F2_num := {c['F2_num']}",
            f"  F2_den := {c['F2_den']}",
            f"  v0_blk := {fmt_int_arr(c['v0_blk'])}",
            f"  v2_blk := {fmt_int_arr(c['vneg_blk'])}",
            f"  P_arr := {tag}_P",
            f"  V0 := {tag}_V0",
            f"  TV0 := {tag}_TV0",
            f"  V2 := {tag}_Vneg",
            f"  TV2 := {tag}_TVneg",
            f"  ep0 := {tag}_ep0",
            f"  ep1 := {tag}_ep1",
            f"  blk_0_pp := {tag}_b0pp",
            f"  blk_0_pm := {tag}_b0pm",
            f"  blk_0_mp := {tag}_b0mp",
            f"  blk_0_mm := {tag}_b0mm",
            f"  blk_2_p := {tag}_b2p",
            f"  blk_2_m := {tag}_b2m",
            f"  blk_4_p := {tag}_b4p",
            f"  blk_4_m := {tag}_b4m",
            f"  blk_6_raw := {tag}_b6",
            "}",
            "",
            f"private theorem {tag}_hdr : checkChord2JHeader {tag}Cert = true := by decide +kernel",
            f"private theorem {tag}_core_P : checkChord2JP {tag}Cert = true := by decide +kernel",
            f"private theorem {tag}_core_vecs : checkChord2JVecs {tag}Cert = true := by decide +kernel",
            f"set_option maxHeartbeats 600000 in",
            f"private theorem {tag}_core_ep0 : checkChord2JEp {tag}Cert {tag}Cert.ep0 = true := by decide +kernel",
            f"set_option maxHeartbeats 600000 in",
            f"private theorem {tag}_core_ep1 : checkChord2JEp {tag}Cert {tag}Cert.ep1 = true := by decide +kernel",
            f"private theorem {tag}_core : checkChord2JCore {tag}Cert = true :=",
            f"  checkChord2JCore_of_parts {tag}Cert {tag}_core_P {tag}_core_vecs {tag}_core_ep0 {tag}_core_ep1",
            f"private theorem {tag}_b0pp_chk :",
            f"    (checkOrbitCoverage {tag}Cert.geom.χ (k4Pred {tag}Cert.geom 1 1) (k4OrbitList {tag}Cert.geom 1 1) {tag}Cert.blk_0_pp.reps &&",
            f"     checkBlockCholPair {tag}Cert.blk_0_pp.reps.size",
            f"       (orbW {tag}Cert.geom (k4OrbitList {tag}Cert.geom 1 1) {tag}Cert.blk_0_pp.reps)",
            f"       (orbM {tag}Cert.geom (k4OrbitList {tag}Cert.geom 1 1) {tag}Cert.blk_0_pp.reps)",
            f"       true {tag}Cert.v0_blk {tag}Cert.μ0_num {tag}Cert.μ0_den {tag}Cert.q_num {tag}Cert.q_den",
            f"       {tag}Cert.blk_0_pp.sc_p_num {tag}Cert.blk_0_pp.sc_p_den {tag}Cert.blk_0_pp.sc_m_num {tag}Cert.blk_0_pp.sc_m_den",
            f"       {tag}Cert.blk_0_pp.L_p {tag}Cert.blk_0_pp.L_m) = true := by decide +kernel",
            f"private theorem {tag}_b0pm_chk : checkK4UndeflBlock {tag}Cert.geom 1 (-1) {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_0_pm = true := by decide +kernel",
            f"private theorem {tag}_b0mp_chk : checkK4UndeflBlock {tag}Cert.geom (-1) 1 {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_0_mp = true := by decide +kernel",
            f"private theorem {tag}_b0mm_chk : checkK4UndeflBlock {tag}Cert.geom (-1) (-1) {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_0_mm = true := by decide +kernel",
            f"private theorem {tag}_b2p_chk  : checkJUndeflBlock {tag}Cert.geom 1 1 {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_2_p = true := by decide +kernel",
            f"private theorem {tag}_b2m_chk :",
            f"    (checkOrbitCoverage {tag}Cert.geom.χ (jPredC {tag}Cert.geom 1 (-1)) (jOrbitList {tag}Cert.geom (-1)) {tag}Cert.blk_2_m.reps &&",
            f"     checkBlockCholPair {tag}Cert.blk_2_m.reps.size",
            f"       (orbW {tag}Cert.geom (jOrbitList {tag}Cert.geom (-1)) {tag}Cert.blk_2_m.reps)",
            f"       (orbM {tag}Cert.geom (jOrbitList {tag}Cert.geom (-1)) {tag}Cert.blk_2_m.reps)",
            f"       true {tag}Cert.v2_blk {tag}Cert.μ2_num {tag}Cert.μ2_den {tag}Cert.q_num {tag}Cert.q_den",
            f"       {tag}Cert.blk_2_m.sc_p_num {tag}Cert.blk_2_m.sc_p_den {tag}Cert.blk_2_m.sc_m_num {tag}Cert.blk_2_m.sc_m_den",
            f"       {tag}Cert.blk_2_m.L_p {tag}Cert.blk_2_m.L_m) = true := by decide +kernel",
            f"private theorem {tag}_b4p_chk  : checkJUndeflBlock {tag}Cert.geom 2 1 {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_4_p = true := by decide +kernel",
            f"private theorem {tag}_b4m_chk  : checkJUndeflBlock {tag}Cert.geom 2 (-1) {tag}Cert.q_num {tag}Cert.q_den {tag}Cert.blk_4_m = true := by decide +kernel",
            f"private theorem {tag}_b6_chk :",
            f"    (checkOrbitCoverage {tag}Cert.geom.χ (rawPredC {tag}Cert.geom) (fun p => [(p, 1, false)]) {tag}Cert.blk_6_raw.reps &&",
            f"     checkPosVecFn {tag}Cert.blk_6_raw.reps.size",
            f"       (orbM {tag}Cert.geom (fun p => [(p, 1, false)]) {tag}Cert.blk_6_raw.reps)",
            f"       (orbW {tag}Cert.geom (fun p => [(p, 1, false)]) {tag}Cert.blk_6_raw.reps)",
            f"       {tag}Cert.blk_6_raw.u_vec {tag}Cert.q_num {tag}Cert.q_den) = true := by decide +kernel",
            "",
            f"theorem {tag}Cert_valid : checkWSymmChordCert2J {tag}Cert = true := by",
            f"  unfold checkWSymmChordCert2J checkChord2JBlocks",
            f"  simp only [{tag}_hdr, {tag}_core, {tag}_b0pp_chk, {tag}_b0pm_chk, {tag}_b0mp_chk, {tag}_b0mm_chk,",
            f"    {tag}_b2p_chk, {tag}_b2m_chk, {tag}_b4p_chk, {tag}_b4m_chk, {tag}_b6_chk, Bool.and_self]",
        ])
        ep_field = ".base"
        master_thm = "exists_real_cart_rayleigh_of_wSymmChordCert2J"

    dsimp0 = f"{tag}Cert, {tag}_ep0" if mode == "r0" else f"{tag}Cert, {tag}_ep0, {tag}_ep0_base"
    dsimp1 = f"{tag}Cert, {tag}_ep1" if mode == "r0" else f"{tag}Cert, {tag}_ep1, {tag}_ep1_base"
    lines.extend([
        "",
        f"def aIntQ : ℚ := ({a_int.numerator} : ℚ) / {a_int.denominator}",
        f"def aSlQ : ℚ := ({a_sl.numerator} : ℚ) / {a_sl.denominator}",
        "",
        f"/-- Pure-kernel continuous-chord variational MPS bound across `D ∈ [{c['k0']}, {c['k1']}]` for all even `L ≥ {c['L0']}`. -/",
        f"theorem variational_bound (D : ℝ) (hD0 : {fmt_q_real(D0)} ≤ D) (hD1 : D ≤ {fmt_q_real(D1)})",
        f"    {{L : ℕ}} (hL_even : Even L) (hL_ge : {c['L0']} ≤ L) :",
        f"    ∃ ψ : Spin1Cfg L → ℝ, 0 < dotProduct ψ ψ ∧",
        f"      dotProduct ψ ((H_spin1 L (by omega) D rotI).mulVec ψ) +",
        f"        (((aIntQ : ℝ) + (aSlQ : ℝ) * D) * (L : ℝ)) * dotProduct ψ ψ ≤ 0 := by",
        f"  have ha0 : (aIntQ : ℝ) + (aSlQ : ℝ) * (({tag}Cert.ep0{ep_field}.D_num : ℝ) / ({tag}Cert.c_den : ℝ)) =",
        f"      ({tag}Cert.ep0{ep_field}.a_num : ℝ) / ({tag}Cert.c_den : ℝ) := by",
        f"    dsimp [aIntQ, aSlQ, {dsimp0}]; norm_num",
        f"  have ha1 : (aIntQ : ℝ) + (aSlQ : ℝ) * (({tag}Cert.ep1{ep_field}.D_num : ℝ) / ({tag}Cert.c_den : ℝ)) =",
        f"      ({tag}Cert.ep1{ep_field}.a_num : ℝ) / ({tag}Cert.c_den : ℝ) := by",
        f"    dsimp [aIntQ, aSlQ, {dsimp1}]; norm_num",
        f"  have hD0' : (({tag}Cert.ep0{ep_field}.D_num : ℝ) / ({tag}Cert.c_den : ℝ)) ≤ D := by",
        f"    dsimp [{dsimp0}]; linarith",
        f"  have hD1' : D ≤ (({tag}Cert.ep1{ep_field}.D_num : ℝ) / ({tag}Cert.c_den : ℝ)) := by",
        f"    dsimp [{dsimp1}]; linarith",
        f"  exact {master_thm} {tag}Cert {tag}Cert_valid ha0 ha1 D hD0' hD1' hL_even hL_ge",
        "",
        f"end HaldaneMacroBand.MPSCerts.{mod}",
        "",
    ])
    return "\n".join(lines)


def _worker(args):
    ch, L0 = args
    t0 = time.monotonic()
    cert = synthesize_one_chord(ch, L0=L0)
    lean_txt = emit_chord_lean(cert)
    return cert["chord_idx"], cert, lean_txt, round(time.monotonic() - t0, 2)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--in-json", type=Path, default=DATA_DIR / "wsymm_adaptive_chi_all32_chords.json")
    ap.add_argument("--cert-json", type=Path, default=DATA_DIR / "mps_chord_certs_all32.json")
    ap.add_argument("--L0", type=int, default=112)
    ap.add_argument("--chords", type=str, default="all", help="Comma-separated chord indices or 'all'")
    ap.add_argument("--check", action="store_true", help="Pure-stdlib bit-exact regeneration check against saved cert JSON")
    args = ap.parse_args()

    if args.check:
        def _no_dup_pairs(pairs):
            d = {}
            for k, v in pairs:
                if k in d:
                    raise RuntimeError(f"Duplicate JSON key: {k}")
                d[k] = v
            return d
        saved = json.loads(args.cert_json.read_text(encoding="utf-8"), parse_float=F, object_pairs_hook=_no_dup_pairs)
        for c in saved["chords"]:
            verify_chord_cert_exact(c)
            expected = emit_chord_lean(c)
            path = LEAN_MPS_DIR / f"Chord_{c['chord_idx']:02d}.lean"
            require(path.exists() and path.read_text(encoding="utf-8") == expected, f"Bit-exact mismatch in {path}")
        print(f"[CHECK PASS] {len(saved['chords'])} MPS chord certificates verified & bit-exact!", flush=True)
        return

    LEAN_MPS_DIR.mkdir(parents=True, exist_ok=True)

    src = json.loads(args.in_json.read_text())["chords"]
    if args.chords == "all":
        sel = src
    else:
        want = {int(x) for x in args.chords.split(",")}
        sel = [c for c in src if c["chord_idx"] in want]

    t0 = time.monotonic()
    certs_by_idx = {}
    with ProcessPoolExecutor(max_workers=4) as ex:
        futs = [ex.submit(_worker, (ch, args.L0)) for ch in sel]
        for f in as_completed(futs):
            idx, cert, lean_txt, dt = f.result()
            certs_by_idx[idx] = cert
            out_lean = LEAN_MPS_DIR / f"Chord_{idx:02d}.lean"
            out_lean.write_text(lean_txt)
            ep0, ep1 = cert["ep0"], cert["ep1"]
            print(
                f"  Chord_{idx:02d} [{cert['k0']}, {cert['k1']}] ({cert['cert_mode']:3s}, chi={cert['geom']['chi']:2d}): {dt:.1f}s | "
                f"pos_blks={cert['n_pos_blocks']}/8 | extra=({ep0['extra_u']}e-6, {ep1['extra_u']}e-6) | Lean={len(lean_txt)//1024}KB",
                flush=True,
            )

    ordered = [certs_by_idx[k] for k in sorted(certs_by_idx)]
    args.cert_json.write_text(json.dumps({"L0": args.L0, "chords": ordered}, indent=2))
    print(f"Synthesized & verified {len(ordered)} MPS chord certificates in {time.monotonic() - t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
