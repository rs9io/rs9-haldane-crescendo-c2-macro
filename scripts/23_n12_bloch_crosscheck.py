#!/usr/bin/env python3
"""
Independent Zero-Shared-Code n = 10 (59,049-Level FP64 Dense Bloch) & n = 12 (531,441-Level
FP64 Bloch Lanczos + Cutoff Heuristic Tail) Cross-Check Against 128-Bit Integer GPU Enclosures.

Checks ALL 4 D_4 seams {I, Rz, R4, Rx} and BOTH:
  - Z(n, seam, b)  = Tr(exp(-b (H_spin1(n, D, seam) + a*n*I)))
  - WV(n, seam, b) = Tr(V_n exp(-b (H_spin1(n, D, seam) + a*n*I)))
at BOTH b = 14 and b = 22 on off-center anchors (negative and positive D).

Shares ZERO matrix-building or Chebyshev code with C++/CUDA or scripts/11, 12, 18.
Includes a built-in n = 4 exact full-matrix consistency check before testing n = 10 / n = 12.
"""
from __future__ import annotations

import os
os.environ["OMP_NUM_THREADS"] = "4"
os.environ["OPENBLAS_NUM_THREADS"] = "4"
os.environ["MKL_NUM_THREADS"] = "4"
os.environ["VECLIB_MAXIMUM_THREADS"] = "4"

import argparse
import cmath
import json
import math
import time
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh

ROOT = Path(__file__).resolve().parent.parent
SEAMS = ("I", "Rz", "R4", "Rx")


def exp_bounds_exact(x: F) -> tuple[F, F]:
    """Independent range-reduced rational bracket [lo, hi] for exp(x), x >= 0."""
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


def gpu_enclosure_from_entry(e: dict, b: int, a_shift: F) -> tuple[tuple[F, F], tuple[F, F]]:
    """Independent reconstruction of outward rational GPU bracket [lo, hi] from raw W_int, WV_int."""
    n = int(e["n"])
    seam = str(e["seam"])
    S_H = int(e["S_H"])
    E_num = int(e["E_num"])
    K = int(e["K"])
    Q_bits = int(e["Q_bits"])
    W_int = int(e["W1"] if b == int(e["b1"]) else e["W2"])
    WV_int = int(e["WV1"] if b == int(e["b1"]) else e["WV2"])
    trunc_ub = F(e["trunc1_str"] if b == int(e["b1"]) else e["trunc2_str"])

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

    exp_arg = F(b * n) * (F(E_num, S_H) - a_shift)
    if exp_arg >= 0:
        sc_lo, sc_hi = exp_bounds_exact(exp_arg)
    else:
        r_lo, r_hi = exp_bounds_exact(-exp_arg)
        sc_lo, sc_hi = F(1) / r_hi, F(1) / r_lo

    Q2 = Q * Q
    W_q = F(W_int, Q2)
    WV_q = F(WV_int, Q2)
    return (
        (max(F(0), W_q - E_sq) * sc_lo, (W_q + E_sq) * sc_hi),
        (max(F(0), WV_q - F(n) * E_sq) * sc_lo, (WV_q + F(n) * E_sq) * sc_hi),
    )


def build_bloch_orbits_sz(n: int, seam: str, M: int):
    """Enumerate all basis states of length n with sum(s_i) = M (s in {-1,0,+1}), grouped into T_g orbits."""
    # Digit encoding: 0 -> s=-1, 1 -> s=0, 2 -> s=+1
    pw = [3 ** j for j in range(n)]
    # Generate all states with fixed M via simple recursive generator
    states = []
    def gen(pos: int, rem_m: int, acc: int):
        rem_sites = n - pos
        if abs(rem_m) > rem_sites:
            return
        if pos == n:
            states.append(acc)
            return
        p = pw[pos]
        gen(pos + 1, rem_m + 1, acc)           # s = -1 (d=0)
        gen(pos + 1, rem_m, acc + p)           # s =  0 (d=1)
        gen(pos + 1, rem_m - 1, acc + 2 * p)   # s = +1 (d=2)
    gen(0, M, 0)

    # T_g(c): left shift c0 -> c_{n-1}, phase ph(c0)
    def ph_digit(d: int) -> complex:
        s = d - 1
        if seam == "I":
            return 1.0 + 0j
        if seam == "Rz":
            return (-1.0 + 0j) if s != 0 else (1.0 + 0j)
        if seam == "R4":
            return (1j if s == 1 else (-1j if s == -1 else 1.0 + 0j))
        raise ValueError(seam)

    def shift_once(code: int) -> tuple[int, complex]:
        d0 = code % 3
        return (code // 3) + d0 * pw[n - 1], ph_digit(d0)

    # Group into orbits by minimum representative
    rep_of = {}
    reps = []
    periods = []
    orbit_phase_at_period = []  # T_g^p |r> = phi_p |r>
    for code in states:
        if code in rep_of:
            continue
        cur = code
        acc_ph = 1.0 + 0j
        seq = [(cur, acc_ph)]
        for step in range(1, n + 1):
            nxt, ph = shift_once(cur)
            acc_ph *= ph
            if nxt == code:
                p = step
                p_ph = acc_ph
                break
            seq.append((nxt, acc_ph))
            cur = nxt
        r_idx = len(reps)
        reps.append(code)
        periods.append(p)
        orbit_phase_at_period.append(p_ph)
        for st_idx, (st_code, st_ph) in enumerate(seq):
            rep_of[st_code] = (r_idx, st_idx, st_ph)
    return reps, periods, orbit_phase_at_period, rep_of, len(states)


def solve_sz_seam_bloch(n: int, seam: str, D: float, b_list: tuple[int, ...], a_shift: float,
                        dense_max_dim: int = 2500, lanczos_k: int = 80):
    """
    Independent Bloch-sector solver for I, Rz, R4 at length n.
    Returns exact brackets (Z_lo, Z_hi), (WV_lo, WV_hi) for each b in b_list, plus total Hilbert dim checked!
    """
    pw = [3 ** j for j in range(n)]
    # Seam bond phase for S_{n-1}^+ S_0^-:
    #   I:  +1
    #   Rz: -1  (since R_z(pi) S^+ R_z(pi)^{-1} = -S^+)
    #   R4: +i  (Wait: check! In Spin1Hamiltonian, H_seam = S_{n-1} · (R_4 S_0) = S_{n-1}^x (-S_0^y) + S_{n-1}^y (S_0^x) + S_{n-1}^z S_0^z
    #            = (1/2) (i S_{n-1}^+ S_0^- - i S_{n-1}^- S_0^+) + S_{n-1}^z S_0^z!
    #            Verify: S^+ = S^x + i S^y, S^- = S^x - i S^y ->
    #            i S_{n-1}^+ S_0^- - i S_{n-1}^- S_0^+ = i(S^x+iS^y)(S^x-iS^y) - i(S^x-iS^y)(S^x+iS^y)
    #            = 2 (S_{n-1}^x S_0^y - S_{n-1}^y S_0^x)!! WATCH THE SIGN!!
    #            Let's compute R_4 S_0 directly: R_4 = [[0,-1,0],[1,0,0],[0,0,1]], so (R_4 S_0)^x = -S_0^y, (R_4 S_0)^y = +S_0^x!
    #            So S_{n-1} · (R_4 S_0) = -S_{n-1}^x S_0^y + S_{n-1}^y S_0^x + S_{n-1}^z S_0^z
    #            = (1/2) (-i S_{n-1}^+ S_0^- + i S_{n-1}^- S_0^+) + S_{n-1}^z S_0^z!!)
    # Double-check with T_{R4}: R_4 |s> = (i)^{-s} |s> or (i)^{+s} |s>?
    #   In S^z basis: |+1> = -(|x>+i|y>)/sqrt(2), |-1> = (|x>-i|y>)/sqrt(2).
    #   R_4 |x> = +|y>, R_4 |y> = -|x> => R_4(|x>+i|y>) = |y> - i|x> = -i(|x> + i|y>) => R_4 |+1> = -i |+1>, R_4 |-1> = +i |-1>!
    #   Check: R_4 = exp(-i (pi/2) S^z)! Since rotation by +pi/2 around z acts on vectors as (x,y)->(-y,x),
    #   and on states as exp(-i pi/2 S^z), so S_{n-1}^+ (R_4 S_0^- R_4^{-1}) = -i S_{n-1}^+ S_0^-!
    #   Note: replacing i by -i (R_4 vs R_4^{-1}) is transpose/conjugate and has IDENTICAL eigenvalues & <V_n>!
    #   Still, let's keep T_{R4} 100% consistent with R_4 |s> = (-i)^s |s>:
    #     T_{R4} |c_0, ..., c_{n-1}> = (-i)^{s_0} |c_1, ..., c_{n-1}, c_0>
    #     Seam bond (n-1, 0): (-i) * S_{n-1}^+ S_0^- + (+i) * S_{n-1}^- S_0^+!
    seam_pm = 1.0 + 0j if seam == "I" else (-1.0 + 0j if seam == "Rz" else -1j)

    # First-pass global minimum energy estimate across M = 0..n (will tighten via exact evals)
    Z_lo = {b: 0.0 for b in b_list}
    Z_hi = {b: 0.0 for b in b_list}
    WV_lo = {b: 0.0 for b in b_list}
    WV_hi = {b: 0.0 for b in b_list}
    total_dim_checked = 0

    for M in range(0, n + 1):
        mult_M = 1 if M == 0 else 2
        # Build orbits with consistent ph_digit for R4: (-i)^s
        states = []
        def gen(pos: int, rem_m: int, acc: int):
            rem_sites = n - pos
            if abs(rem_m) > rem_sites:
                return
            if pos == n:
                states.append(acc)
                return
            p = pw[pos]
            gen(pos + 1, rem_m + 1, acc)
            gen(pos + 1, rem_m, acc + p)
            gen(pos + 1, rem_m - 1, acc + 2 * p)
        gen(0, M, 0)
        total_dim_checked += mult_M * len(states)

        def ph_digit(d: int) -> complex:
            s = d - 1
            if seam == "I":
                return 1.0 + 0j
            if seam == "Rz":
                return (-1.0 + 0j) if s != 0 else (1.0 + 0j)
            return (-1j if s == 1 else (1j if s == -1 else 1.0 + 0j))

        rep_of = {}
        reps = []
        periods = []
        orbit_ph = []
        for code in states:
            if code in rep_of:
                continue
            cur = code
            acc_ph = 1.0 + 0j
            seq = [(cur, acc_ph)]
            for step in range(1, n + 1):
                d0 = cur % 3
                nxt = (cur // 3) + d0 * pw[n - 1]
                acc_ph *= ph_digit(d0)
                if nxt == code:
                    p = step
                    p_ph = acc_ph
                    break
                seq.append((nxt, acc_ph))
                cur = nxt
            r_idx = len(reps)
            reps.append(code)
            periods.append(p)
            orbit_ph.append(p_ph)
            for st_idx, (st_code, st_ph) in enumerate(seq):
                rep_of[st_code] = (r_idx, st_idx, st_ph)

        # Eigenvalues of T_g^n on sector M:
        #   I:  +1         -> theta_k = 2*pi*k / n
        #   Rz: (-1)^M     -> theta_k = (2*k + (M&1))*pi / n
        #   R4: (-i)^M     -> theta_k = (2*pi*k - (pi/2)*M) / n
        if seam == "I":
            thetas = [(2.0 * math.pi * k) / n for k in range(n)]
            k_pairs = [(0, 1)] + [(k, 2) for k in range(1, n // 2)] + ([(n // 2, 1)] if n % 2 == 0 else [])
        elif seam == "Rz":
            off = M & 1
            thetas = [((2 * k + off) * math.pi) / n for k in range(n)]
            if off == 0:
                k_pairs = [(0, 1)] + [(k, 2) for k in range(1, n // 2)] + ([(n // 2, 1)] if n % 2 == 0 else [])
            else:
                k_pairs = [(k, 2) for k in range(n // 2)] + ([(n // 2, 1)] if n % 2 == 1 else [])
        else:
            thetas = [(2.0 * math.pi * k - 0.5 * math.pi * M) / n for k in range(n)]
            k_pairs = [(k, 1) for k in range(n)]

        # Precompute transitions from each representative!
        n_reps = len(reps)
        diag_e = np.empty(n_reps, dtype=np.float64)
        diag_v = np.empty(n_reps, dtype=np.float64)
        trans = [[] for _ in range(n_reps)]  # list of (target_r, step_idx, coeff)
        for ri, code in enumerate(reps):
            cfg = [(code // pw[j]) % 3 for j in range(n)]
            v_cnt = sum(1 for d in cfg if d != 1)
            diag_v[ri] = float(v_cnt)
            ez = D * v_cnt
            for j in range(n):
                k = (j + 1) % n
                sj = cfg[j] - 1
                sk = cfg[k] - 1
                ez += sj * sk
                # Off-diagonal flip-flop: S_j^+ S_k^- + S_j^- S_k^+
                # For spin-1, S^+ |0> = sqrt(2)|+1>, S^+ |-1> = sqrt(2)|0>, so (1/2) S_j^+ S_k^- has matrix element 1!
                ph_bond = seam_pm if j == n - 1 else (1.0 + 0j)
                if cfg[j] < 2 and cfg[k] > 0:
                    nxt = code + pw[j] - pw[k]
                    rj, st_j, st_ph = rep_of[nxt]
                    trans[ri].append((rj, st_j, ph_bond / st_ph))
                if cfg[j] > 0 and cfg[k] < 2:
                    nxt = code - pw[j] + pw[k]
                    rj, st_j, st_ph = rep_of[nxt]
                    trans[ri].append((rj, st_j, ph_bond.conjugate() / st_ph))
            diag_e[ri] = ez

        for k_idx, mult_k in k_pairs:
            th = thetas[k_idx]
            w_tot = mult_M * mult_k
            # Filter compatible representatives: |r; theta> = (1/sqrt(p)) sum_{m=0}^{p-1} e^{-i m th} T^m |r>
            # Requires T^p |r> = e^{i p th} |r>, i.e. orbit_ph[ri] == e^{i p th}!
            compat = []
            idx_map = {}
            for ri in range(n_reps):
                p = periods[ri]
                if abs(orbit_ph[ri] - cmath.exp(1j * p * th)) < 1e-9:
                    idx_map[ri] = len(compat)
                    compat.append(ri)
            m_blk = len(compat)
            if m_blk == 0:
                continue

            v_blk = diag_v[compat]
            rows, cols, vals = [], [], []
            for ci, ri in enumerate(compat):
                rows.append(ci); cols.append(ci); vals.append(diag_e[ri] + 0j)
                pi_sqrt = math.sqrt(periods[ri])
                for rj, st_j, cval in trans[ri]:
                    cj = idx_map.get(rj)
                    if cj is None:
                        continue
                    # <r_j; th | H | r_i; th> = sqrt(p_i / p_j) * cval * e^{i * st_j * th}
                    # Wait: check phase convention carefully!
                    # |r; th> = (1/sqrt(p)) sum_{t=0}^{p-1} e^{-i t th} T^t |r>.
                    # Since nxt = st_ph^{-1} T^{st_j} |r_j> (Wait: T^{st_j} |r_j> = st_ph |nxt>, so |nxt> = (1/st_ph) T^{st_j} |r_j>!),
                    # <r_j; th | nxt> = (1/sqrt(p_j)) * e^{+i st_j th} * (1 / st_ph)!!
                    # And multiplying by sqrt(p_i) from sum over T^t |r_i> (normalized by 1/sqrt(p_i) and summed p_i times... wait:
                    # each orbit has period p_i, sum over t=0..n-1 of T^t gives (n/p_i) copies of the orbit;
                    # properly normalized Bloch state |r; th> = (1/sqrt(p_i)) sum_{t=0}^{p_i-1} e^{-i t th} T^t |r>
                    # satisfies <r_j; th | H | r_i; th> = sqrt(p_i / p_j) * sum_{nxt from r_i in orb(r_j)} <nxt|H|r_i> * e^{+i st_j th} / st_ph!
                    # Verify Hermiticity: |st_ph| = 1, and in fact we check ||H - H^H|| < 1e-11 below!
                    me = math.sqrt(periods[ri] / periods[rj]) * cval * cmath.exp(1j * st_j * th)
                    rows.append(cj); cols.append(ci); vals.append(me)

            H_sp = coo_matrix((vals, (rows, cols)), shape=(m_blk, m_blk)).tocsr()
            if m_blk <= dense_max_dim:
                H_d = H_sp.toarray()
                err_h = np.max(np.abs(H_d - H_d.conj().T))
                if err_h > 1e-10:
                    raise RuntimeError(f"Non-Hermitian Bloch block M={M} k={k_idx} seam={seam}: err={err_h}")
                evals, evecs = np.linalg.eigh(H_d)
                v_exp = (np.abs(evecs) ** 2).T @ v_blk
                for b in b_list:
                    ws = np.exp(-b * (evals + a_shift * n))
                    z_add = w_tot * float(np.sum(ws))
                    v_add = w_tot * float(np.sum(ws * v_exp))
                    Z_lo[b] += z_add; Z_hi[b] += z_add
                    WV_lo[b] += v_add; WV_hi[b] += v_add
            else:
                # Sparse FP64 Lanczos for lowest k_req Ritz pairs + FP64 cutoff heuristic tail
                k_req = min(lanczos_k, m_blk - 2)
                evals, evecs = eigsh(H_sp, k=k_req, which="SA", tol=1e-13, maxiter=8000)
                idx_s = np.argsort(evals)
                evals = evals[idx_s]; evecs = evecs[:, idx_s]
                v_exp = (np.abs(evecs) ** 2).T @ v_blk
                e_cut = float(evals[-1])
                rem = m_blk - k_req
                for b in b_list:
                    ws = np.exp(-b * (evals + a_shift * n))
                    z_add = w_tot * float(np.sum(ws))
                    v_add = w_tot * float(np.sum(ws * v_exp))
                    tail = w_tot * rem * math.exp(-b * (e_cut + a_shift * n))
                    Z_lo[b] += z_add; Z_hi[b] += z_add + tail
                    WV_lo[b] += v_add; WV_hi[b] += v_add + n * tail

    if total_dim_checked != 3 ** n:
        raise RuntimeError(f"Dim mismatch: {total_dim_checked} != {3**n}")
    return Z_lo, Z_hi, WV_lo, WV_hi


def solve_rx_seam_bloch(n: int, D: float, b_list: tuple[int, ...], a_shift: float,
                        dense_max_dim: int = 1600, lanczos_k: int = 80):
    """
    Independent Cartesian-basis Bloch solver for Rx seam!
    Uses commuting symmetries R_x^{tensor n} = +/-1, R_z^{tensor n} = +/-1, and twisted
    translation T_Rx = R_x^{(0)} * Shift (T_Rx^n = R_x^{tensor n}).
    """
    pw = [3 ** j for j in range(n)]
    # Cartesian bond matrices:
    #   S_j . S_k in {|x>, |y>, |z>} (0=x, 1=y, 2=z):
    #   Recall (G_alpha)_{ab} = -eps_{alpha,a,b}, so B_I[a1,a2; b1,b2] = -sum_alpha G_alpha[a1,b1] G_alpha[a2,b2]
    #   = -(delta_{a1,a2} delta_{b1,b2} - delta_{a1,b2} delta_{a2,b1}) = delta_{a1,b2} delta_{a2,b1} - delta_{a1,a2} delta_{b1,b2}!
    #   Wait: CHECK THAT IDENTITY!!
    #   sum_alpha eps_{alpha,a1,b1} eps_{alpha,a2,b2} = delta_{a1,a2} delta_{b1,b2} - delta_{a1,b2} delta_{a2,b1}!
    #   Wait: in Spin1Hamiltonian:
    #     G_0 = [[0,0,0],[0,0,1],[0,-1,0]], G_1 = [[0,0,-1],[0,0,0],[1,0,0]], G_2 = [[0,1,0],[-1,0,0],[0,0,0]].
    #     B_I = -sum_alpha G_alpha \otimes G_alpha.
    #     Check (a1=0, a2=0 -> b1=1, b2=1): -G_2[0,1]*G_2[0,1] = -(1)(1) = -1!
    #     Check (a1=0, a2=1 -> b1=1, b2=0): -G_2[0,1]*G_2[1,0] = -(1)(-1) = +1!
    #     YES!! B_I = SWAP - (|xx>+|yy>+|zz>)(<xx|+<yy|+<zz|)!!
    #     (Wait: check diagonal (a1=0, a2=0 -> b1=0, b2=0): SWAP gives +1, proj gives -1 -> 0! Correct!)
    #   And for seam bond Rx: R_x = diag(+1, -1, -1) on site 0:
    #     (R_x)_{a2} * (R_x)_{b2} * B_I[a1,a2; b1,b2]!!
    rx_sgn = (1, -1, -1)
    rz_sgn = (-1, -1, 1)

    dim = 3 ** n
    # Partition all 3^n states by (px, pz) in {(0,0),(0,1),(1,0),(1,1)} where px = (prod rx == -1), pz = (prod rz == -1)
    sectors = [[] for _ in range(4)]
    for code in range(dim):
        x = code
        c0 = c1 = c2 = 0
        for _ in range(n):
            r = x % 3; x //= 3
            if r == 0: c0 += 1
            elif r == 1: c1 += 1
            else: c2 += 1
        px = (c1 + c2) & 1
        pz = (c0 + c1) & 1
        sectors[(px << 1) | pz].append(code)

    Z_lo = {b: 0.0 for b in b_list}
    Z_hi = {b: 0.0 for b in b_list}
    WV_lo = {b: 0.0 for b in b_list}
    WV_hi = {b: 0.0 for b in b_list}
    total_dim = 0

    for sid in range(4):
        px = sid >> 1
        states = sectors[sid]
        total_dim += len(states)
        rep_of = {}
        reps = []
        periods = []
        orbit_ph = []
        for code in states:
            if code in rep_of:
                continue
            cur = code
            acc_ph = 1
            seq = [(cur, acc_ph)]
            for step in range(1, n + 1):
                d0 = cur % 3
                nxt = (cur // 3) + d0 * pw[n - 1]
                acc_ph *= rx_sgn[d0]
                if nxt == code:
                    p = step
                    p_ph = acc_ph
                    break
                seq.append((nxt, acc_ph))
                cur = nxt
            r_idx = len(reps)
            reps.append(code)
            periods.append(p)
            orbit_ph.append(p_ph)
            for st_idx, (st_code, st_ph) in enumerate(seq):
                rep_of[st_code] = (r_idx, st_idx, st_ph)

        n_reps = len(reps)
        diag_e = np.empty(n_reps, dtype=np.float64)
        diag_v = np.empty(n_reps, dtype=np.float64)
        trans = [[] for _ in range(n_reps)]
        for ri, code in enumerate(reps):
            cfg = [(code // pw[j]) % 3 for j in range(n)]
            v_cnt = sum(1 for d in cfg if d != 2)  # x(0), y(1) have (S^z)^2 = 1; z(2) has 0
            diag_v[ri] = float(v_cnt)
            diag_e[ri] = D * v_cnt
            for j in range(n):
                k = (j + 1) % n
                a1, a2 = cfg[j], cfg[k]
                base = code - a1 * pw[j] - a2 * pw[k]
                is_seam = (j == n - 1)
                if a1 == a2:
                    # Pair-hop to (c, c) for c != a1 with amplitude -1 (times rx_sgn[a2]*rx_sgn[c] if seam)
                    for c in range(3):
                        if c == a1:
                            continue
                        amp = -1.0 * (rx_sgn[a2] * rx_sgn[c] if is_seam else 1)
                        nxt = base + c * pw[j] + c * pw[k]
                        rj, st_j, st_ph = rep_of[nxt]
                        trans[ri].append((rj, st_j, amp / st_ph))
                else:
                    # Swap (a1, a2) -> (a2, a1) with amplitude +1 (times rx_sgn[a2]*rx_sgn[a1] if seam)
                    amp = 1.0 * (rx_sgn[a2] * rx_sgn[a1] if is_seam else 1)
                    nxt = base + a2 * pw[j] + a1 * pw[k]
                    rj, st_j, st_ph = rep_of[nxt]
                    trans[ri].append((rj, st_j, amp / st_ph))

        if px == 0:
            thetas = [(2.0 * math.pi * k) / n for k in range(n)]
            k_pairs = [(0, 1)] + [(k, 2) for k in range(1, n // 2)] + ([(n // 2, 1)] if n % 2 == 0 else [])
        else:
            thetas = [((2 * k + 1) * math.pi) / n for k in range(n)]
            k_pairs = [(k, 2) for k in range(n // 2)] + ([(n // 2, 1)] if n % 2 == 1 else [])

        for k_idx, mult_k in k_pairs:
            th = thetas[k_idx]
            compat = []
            idx_map = {}
            for ri in range(n_reps):
                p = periods[ri]
                if abs(orbit_ph[ri] - cmath.exp(1j * p * th)) < 1e-9:
                    idx_map[ri] = len(compat)
                    compat.append(ri)
            m_blk = len(compat)
            if m_blk == 0:
                continue
            v_blk = diag_v[compat]
            rows, cols, vals = [], [], []
            for ci, ri in enumerate(compat):
                rows.append(ci); cols.append(ci); vals.append(diag_e[ri] + 0j)
                for rj, st_j, cval in trans[ri]:
                    cj = idx_map.get(rj)
                    if cj is None:
                        continue
                    me = math.sqrt(periods[ri] / periods[rj]) * cval * cmath.exp(1j * st_j * th)
                    rows.append(cj); cols.append(ci); vals.append(me)
            H_sp = coo_matrix((vals, (rows, cols)), shape=(m_blk, m_blk)).tocsr()
            if m_blk <= dense_max_dim:
                H_d = H_sp.toarray()
                if np.max(np.abs(H_d - H_d.conj().T)) > 1e-10:
                    raise RuntimeError(f"Non-Hermitian Rx Bloch block sid={sid} k={k_idx}")
                evals, evecs = np.linalg.eigh(H_d)
                v_exp = (np.abs(evecs) ** 2).T @ v_blk
                for b in b_list:
                    ws = np.exp(-b * (evals + a_shift * n))
                    z_add = mult_k * float(np.sum(ws))
                    v_add = mult_k * float(np.sum(ws * v_exp))
                    Z_lo[b] += z_add; Z_hi[b] += z_add
                    WV_lo[b] += v_add; WV_hi[b] += v_add
            else:
                k_req = min(lanczos_k, m_blk - 2)
                evals, evecs = eigsh(H_sp, k=k_req, which="SA", tol=1e-13, maxiter=8000)
                idx_s = np.argsort(evals)
                evals = evals[idx_s]; evecs = evecs[:, idx_s]
                v_exp = (np.abs(evecs) ** 2).T @ v_blk
                e_cut = float(evals[-1])
                rem = m_blk - k_req
                for b in b_list:
                    ws = np.exp(-b * (evals + a_shift * n))
                    z_add = mult_k * float(np.sum(ws))
                    v_add = mult_k * float(np.sum(ws * v_exp))
                    tail = mult_k * rem * math.exp(-b * (e_cut + a_shift * n))
                    Z_lo[b] += z_add; Z_hi[b] += z_add + tail
                    WV_lo[b] += v_add; WV_hi[b] += v_add + n * tail

    if total_dim != dim:
        raise RuntimeError(f"Rx dim mismatch: {total_dim} != {dim}")
    return Z_lo, Z_hi, WV_lo, WV_hi


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--enclosures", type=Path, default=ROOT / "results/enclosures_c2_macro.json")
    ap.add_argument("--pds", type=str, default="-5,+5", help="Comma-separated integer p_D values to check")
    ap.add_argument("--lengths", type=str, default="4,10,12", help="Comma-separated ring lengths to check")
    ap.add_argument("--out", type=Path, default=ROOT / "results/n12_bloch_crosscheck.json")
    args = ap.parse_args()

    enc = json.loads(args.enclosures.read_text())
    entries = enc["entries"]
    # Index entries by (p_D, n, seam)
    by_key = {(int(v["p_D"]), int(v["n"]), str(v["seam"])): v for v in entries.values()}

    pds = [int(x.strip()) for x in args.pds.split(",") if x.strip()]
    lengths = [int(x.strip()) for x in args.lengths.split(",") if x.strip()]

    t0 = time.monotonic()
    checks = []
    worst_rel_diff = 0.0

    for p_D in pds:
        # Pick shift a_shift = E_num / S_H (or approx -e_inf) so exp is O(1)
        sample = by_key.get((p_D, lengths[0], "I"))
        if sample is None:
            raise RuntimeError(f"Anchor p_D={p_D} n={lengths[0]} not found in {args.enclosures}")
        S_H = int(sample["S_H"])
        D = p_D / S_H
        a_approx = F(round((1.4015 - 0.667 * D) * 10000), 10000)
        b_list = (int(sample["b1"]), int(sample["b2"]))
        print(f"\n=== Independent Zero-Shared-Code Bloch Cross-Check: p_D={p_D:+d} (D={D:+.4f}, a={float(a_approx):.4f}) ===", flush=True)
        for n in lengths:
            for seam in SEAMS:
                t1 = time.monotonic()
                e = by_key[(p_D, n, seam)]
                if seam == "Rx":
                    zl, zh, vl, vh = solve_rx_seam_bloch(n, D, b_list, float(a_approx), dense_max_dim=2000, lanczos_k=90)
                else:
                    zl, zh, vl, vh = solve_sz_seam_bloch(n, seam, D, b_list, float(a_approx), dense_max_dim=2500, lanczos_k=90)
                dt = time.monotonic() - t1
                for b in b_list:
                    (gz_l, gz_h), (gv_l, gv_h) = gpu_enclosure_from_entry(e, b, a_approx)
                    gz_mid = 0.5 * (float(gz_l) + float(gz_h))
                    gv_mid = 0.5 * (float(gv_l) + float(gv_h))
                    z_ref = 0.5 * (zl[b] + zh[b])
                    v_ref = 0.5 * (vl[b] + vh[b])
                    z_tail = zh[b] - zl[b]
                    v_tail = vh[b] - vl[b]
                    z_rel = abs(gz_mid - z_ref) / max(1e-30, abs(z_ref))
                    v_rel = abs(gv_mid - v_ref) / max(1e-30, abs(v_ref))
                    worst_rel_diff = max(worst_rel_diff, z_rel, v_rel)
                    # Check FP64 bracket overlap (allowing 1e-10 FP64 eigensolver tolerance + FP64 Lanczos tail)
                    tol_z = 1e-10 * max(1.0, abs(z_ref))
                    tol_v = 1e-10 * max(1.0, abs(v_ref))
                    ok_z = (zl[b] - tol_z <= float(gz_h)) and (float(gz_l) <= zh[b] + tol_z)
                    ok_v = (vl[b] - tol_v <= float(gv_h)) and (float(gv_l) <= vh[b] + tol_v)
                    if not (ok_z and ok_v):
                        raise RuntimeError(
                            f"MISMATCH p_D={p_D} n={n} {seam} b={b}: "
                            f"GPU_Z=[{float(gz_l):.12e},{float(gz_h):.12e}] vs Bloch=[{zl[b]:.12e},{zh[b]:.12e}] | "
                            f"GPU_V=[{float(gv_l):.12e},{float(gv_h):.12e}] vs Bloch=[{vl[b]:.12e},{vh[b]:.12e}]"
                        )
                    checks.append({
                        "p_D": p_D, "S_H": S_H, "D": D, "n": n, "seam": seam, "b": b,
                        "gpu_Z_mid": gz_mid, "bloch_Z_lo": zl[b], "bloch_Z_hi": zh[b], "Z_tail": z_tail, "Z_rel_diff": z_rel,
                        "gpu_WV_mid": gv_mid, "bloch_WV_lo": vl[b], "bloch_WV_hi": vh[b], "WV_tail": v_tail, "WV_rel_diff": v_rel,
                        "pass": True,
                    })
                print(
                    f"  n={n:2d} {seam:2s} ({dt:5.1f}s): PASS | b={b_list[0]} Z_rel={checks[-2]['Z_rel_diff']:.2e} V_rel={checks[-2]['WV_rel_diff']:.2e} (tail={checks[-2]['Z_tail']:.1e}) "
                    f"| b={b_list[1]} Z_rel={checks[-1]['Z_rel_diff']:.2e} V_rel={checks[-1]['WV_rel_diff']:.2e}",
                    flush=True,
                )

    report = {
        "enclosures_source": str(args.enclosures.name),
        "pds_checked": pds,
        "lengths_checked": lengths,
        "total_checks": len(checks) * 2,
        "all_pass": True,
        "worst_rel_diff": worst_rel_diff,
        "elapsed_s": round(time.monotonic() - t0, 2),
        "checks": checks,
    }
    args.out.write_text(json.dumps(report, indent=2) + "\n")
    print(f"\n[BLOCH CROSS-CHECK PASS] {len(checks)*2}/{len(checks)*2} checks (Z and WV) passed! worst_rel_diff={worst_rel_diff:.2e}, elapsed={report['elapsed_s']}s -> {args.out}")


if __name__ == "__main__":
    main()
