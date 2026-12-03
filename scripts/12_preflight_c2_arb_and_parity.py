#!/usr/bin/env python3
"""
Pre-GPU Kernel Verification Gate (100% $0 Local CPU, 60-decimal-digit Arb):
Tests scripts/chebyshev_enclose_c2_cpu across BOTH negative (D = -16/200 = -0.080)
AND positive (D = +25/200 = +0.125) off-center rational anchors, n = 4..6, ALL 4 D_4 seams
{I, Rz, R4, Rx}, b = (14, 22), BOTH compressed AND --uncompressed:
  - 192/192 exact 60-decimal-digit (~200-bit) Arb containment checks (48 distinct records x 4) on BOTH:
      1. Tr(exp(-b (H_spin1(n, D, seam) + a*n*I)))   (from W1, W2)
      2. Tr(V_n exp(-b (H_spin1(n, D, seam) + a*n*I))) (from WV1, WV2)
    using the exact Cauchy-Schwarz squared-norm error bound E_sq and n * E_sq!
  - Checks exact range-reduced exp_bounds_exact(x) (valid for arbitrary x >= 0, fixing the old < 221 cap!)
  - Checks 11 negative CLI tests (rejecting non-integer args, odd S_H, bad seam, narrowing, spectral-envelope violation, divisor overflow, etc.)
  - Saves data/preflight_c2_arb_report.json.
"""
import os
os.environ["OMP_NUM_THREADS"] = "4"
os.environ["OPENBLAS_NUM_THREADS"] = "4"
os.environ["MKL_NUM_THREADS"] = "4"
os.environ["VECLIB_MAXIMUM_THREADS"] = "4"

import json
import math
import re
import subprocess
import tempfile
import time
from fractions import Fraction as F
from pathlib import Path
import numpy as np
import flint as fl

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
CPU_BIN = ROOT / "scripts/chebyshev_enclose_c2_cpu"
SEAMS = ("I", "Rz", "R4", "Rx")

# Cartesian generators matching Spin1Hamiltonian.lean
G_MAT = [
    [[0, 0, 0], [0, 0, 1], [0, -1, 0]],
    [[0, 0, -1], [0, 0, 0], [1, 0, 0]],
    [[0, 1, 0], [-1, 0, 0], [0, 0, 0]],
]
ROTS = {
    "I":  [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
    "Rz": [[-1, 0, 0], [0, -1, 0], [0, 0, 1]],
    "R4": [[0, -1, 0], [1, 0, 0], [0, 0, 1]],
    "Rx": [[1, 0, 0], [0, -1, 0], [0, 0, -1]],
}


def matmul3(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def bond_cart(seam: str):
    g = ROTS[seam]
    gT = [[g[j][i] for j in range(3)] for i in range(3)]
    B = [[0] * 9 for _ in range(9)]
    for alpha in range(3):
        Ga = G_MAT[alpha]
        Ga_g = matmul3(matmul3(g, Ga), gT)
        for a1 in range(3):
            for b1 in range(3):
                for a2 in range(3):
                    for b2 in range(3):
                        B[3 * a1 + a2][3 * b1 + b2] -= Ga[a1][b1] * Ga_g[a2][b2]
    return B


BONDS_CART = {s: bond_cart(s) for s in SEAMS}


def arb_exact_Z_and_WV(n: int, seam: str, p_D: int, S_H: int, b_int: int, a_shift: F):
    """
    Independent 60-decimal-digit (~200-bit) Arb matrix exponential in the REAL Cartesian basis
    for ALL 4 seams {I, Rz, R4, Rx}, computing BOTH:
      Z  = Tr(exp(-b (H_spin1(n, D, seam) + a*n*I)))
      WV = Tr(V_n exp(-b (H_spin1(n, D, seam) + a*n*I)))
    Split by exact commuting Cartesian D_2 parity blocks for I, Rz, Rx (and 2 blocks for R4: R_z parity!).
    """
    fl.ctx.dps = 60
    D_arb = fl.arb(p_D) / fl.arb(S_H)
    a_arb = fl.arb(a_shift.numerator) / fl.arb(a_shift.denominator)
    b_arb = fl.arb(b_int)
    dim = 3 ** n
    pw = [3 ** j for j in range(n)]
    bI, bG = BONDS_CART["I"], BONDS_CART[seam]

    # Sector split: R_z(pi) = diag(-1,-1,+1) commutes with ALL 4 seams I, Rz, R4, Rx!
    # For I, Rz, Rx, all 4 D_2 parities commute; for R4, only R_z parity (2 blocks) commutes!
    if seam == "R4":
        nblk = 2
        def get_sid(c0, c1, c2): return (c0 + c1) & 1
    else:
        nblk = 4
        def get_sid(c0, c1, c2): return (((c1 + c2) & 1) << 1) | ((c0 + c1) & 1)

    sec_states = {s: [] for s in range(nblk)}
    loc = {}
    for code in range(dim):
        x = code
        c0 = c1 = c2 = 0
        for _ in range(n):
            r = x % 3; x //= 3
            if r == 0: c0 += 1
            elif r == 1: c1 += 1
            else: c2 += 1
        sid = get_sid(c0, c1, c2)
        loc[code] = (sid, len(sec_states[sid]))
        sec_states[sid].append(code)

    Z_tot = fl.arb(0)
    WV_tot = fl.arb(0)
    for sid in range(nblk):
        states = sec_states[sid]
        m = len(states)
        H = fl.arb_mat(m, m)
        v_list = [0] * m
        for i, code in enumerate(states):
            cfg = [(code // pw[j]) % 3 for j in range(n)]
            v_i = sum(1 if c in (0, 1) else 0 for c in cfg)
            v_list[i] = v_i
            H[i, i] = D_arb * fl.arb(v_i) + a_arb * fl.arb(n)
            for j in range(n):
                k = (j + 1) % n
                bm = bG if j == n - 1 else bI
                row2 = 3 * cfg[j] + cfg[k]
                base = code - cfg[j] * pw[j] - cfg[k] * pw[k]
                for c1 in range(3):
                    for c2 in range(3):
                        val = bm[row2][3 * c1 + c2]
                        if val != 0:
                            col = base + c1 * pw[j] + c2 * pw[k]
                            s_col, j_idx = loc[col]
                            require(s_col == sid, f"Sector mismatch: {s_col} != {sid}")
                            H[i, j_idx] = H[i, j_idx] + fl.arb(val)
        E = (-b_arb * H).exp()
        for i in range(m):
            eii = E[i, i]
            Z_tot += eii
            WV_tot += fl.arb(v_list[i]) * eii
    return Z_tot, WV_tot


def exp_bounds_exact(x: F) -> tuple[F, F]:
    """Exact range-reduced rational bracket [lo, hi] for exp(x), valid for ALL x >= 0!"""
    require(x >= 0, f"Expected x >= 0, got {x}")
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


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def build_cheb_coeffs_2p64(b1: int, b2: int, W: int):
    """Exact 60-digit Arb scaled Chebyshev coefficients floor(2^64 * c_k(b*W/2)), returning (K, c1, c2, trunc1, trunc2)."""
    fl.ctx.dps = 60
    scale = fl.arb(1 << 64)
    b_max = max(b1, b2)
    z_max = fl.arb(b_max * W) / fl.arb(2)
    K = max(20, int(math.ceil(float(z_max) * 1.15)))
    if K % 2 == 1:
        K += 1
    while True:
        val = (fl.arb(2) * z_max.bessel_i(K + 1, scaled=True)).upper()
        ratio_max = float((z_max / fl.arb(2 * (K + 2))).upper())
        if float(val) < 1e-26 and ratio_max < 0.5:
            break
        K += 2
    def coeffs_for(b_val):
        z = fl.arb(b_val * W) / fl.arb(2)
        cs = []
        for k in range(K + 1):
            ck = z.bessel_i(k, scaled=True)
            if k > 0:
                ck *= fl.arb(2)
            sc = ck * scale
            lo_int = int(math.floor(float(sc.lower())))
            while fl.arb(lo_int + 1) <= sc.lower():
                lo_int += 1
            while fl.arb(lo_int) > sc.lower():
                lo_int -= 1
            require(bool(fl.arb(lo_int) <= sc.lower() and fl.arb(lo_int + 1) > sc.lower()),
                    f"Exact floor failed at W={W}, b={b_val}, k={k}")
            cs.append(max(0, lo_int))
        s_rat = sum(cs) / (1 << 64)
        require(0.999999999999 < s_rat <= 1.0, f"Chebyshev sum failed at W={W}, b={b_val}: {s_rat}")
        ratio = float((z / fl.arb(2 * (K + 2))).upper())
        require(0.0 < ratio < 0.5, f"K={K} too small for z={float(z)}")
        t_first_f = float((fl.arb(2) * z.bessel_i(K + 1, scaled=True)).upper())
        trunc_ub = F(max(t_first_f * 1.05, 1e-34)).limit_denominator(10**38) / (1 - F(ratio + 1e-6).limit_denominator(10**6))
        require(trunc_ub > 0, f"Non-positive trunc_ub: {trunc_ub}")
        return cs, trunc_ub
    c1, tr1 = coeffs_for(b1)
    c2, tr2 = coeffs_for(b2)
    return K, c1, c2, tr1, tr2


def enclose_Z_and_WV_exact(W_int: int, WV_int: int, n: int, seam: str, p_D: int, S_H: int,
                           E_num: int, W: int, K: int, Q_bits: int, b: int, a_shift: F, trunc_ub: F):
    """
    Exact fail-closed Cauchy-Schwarz squared-norm enclosure for BOTH:
      Z  in [Z_lo, Z_hi]
      WV in [WV_lo, WV_hi]   (where WV error is n * Z_err by 0 <= V_n <= n I!)
    """
    Q = 1 << Q_bits
    dim = 3 ** n
    # Per-column L2 rounding error delta_max (in units of 1, i.e. divided by Q):
    # At each Chebyshev step k=1..K, floor_div adds <= 1 per real entry (<= sqrt(2) per complex entry for R4!).
    # Recurrence T_k amplification: sum_{j=1}^k U_{k-j}(1) = k(k+1)/2 (Wait: ||e_k|| <= k * eps_step; sum_k c_k ||e_k||!)
    # Exact rigorous bound on ||y_tilde - y_exact||_2 / Q per column (matching RS9-1479 / neg015):
    #   - Each step floor error per component: 1 (real) or sqrt(2) (complex R4), so per vector <= sqrt(2 if R4 else 1) * sqrt(dim_max_blk) <= sqrt(2*dim)
    #   - Chebyshev recurrence propagation: ||T_k_tilde - T_k||_2 <= (k*(k+1)/2) * sqrt(comp_fac * dim) / Q?
    #     Wait: exact tight bound: ||T_k(M) v|| <= ||v||, and U_m(1) = m + 1, so:
    #       e_1 <= eta, e_k <= 2 e_{k-1} + e_{k-2} + eta? NO, M has ||M|| <= 1 so ||e_k|| = ||sum_{j=1}^k U_{k-j}(M) r_j|| <= sum_{j=1}^k (k-j+1) eta = k(k+1)/2 * eta!
    #   - Accumulator floor error from mul_shr64: <= 1 (or sqrt(2)) per step k=0..K -> (K+1) * eta / Q
    #   - Coefficient floor error from 2^64 truncation: <= (K+1) / 2^64
    #   - Bessel truncation tail: <= trunc_ub
    # Combine rigorously:
    #   delta_max = trunc_ub + (K+1)/2^64 + (sum_{k=1}^K (c_k/2^64) * k*(k+1)/2 + (K+1)) * sqrt(comp_fac * dim) / Q
    # Since sum c_k / 2^64 <= 1 (as sum_{k>=0} c_k = 1 for exp(-z + z*1) = 1!),
    #   sum_{k=1}^K (c_k/2^64) * k*(k+1)/2 <= K*(K+1)/2!
    comp_fac = 2 if seam == "R4" else 1
    # Integer ceil of sqrt(comp_fac * dim)
    s_dim = math.isqrt(comp_fac * dim)
    if s_dim * s_dim < comp_fac * dim:
        s_dim += 1
    delta_max = trunc_ub + F(K + 1, 1 << 64) + F((K * (K + 1) // 2 + (K + 1)) * s_dim, Q)

    # Exact Cauchy-Schwarz squared-norm error (in unrescaled units):
    #   |W_int/Q^2 - Tr(e^{-b(H_shift - W)})| <= 2 * sqrt(dim) * sqrt(W_int)/Q * delta_max + dim * delta_max^2
    sw_dim = math.isqrt(dim * W_int)
    if sw_dim * sw_dim < dim * W_int:
        sw_dim += 1
    E_sq = F(2 * sw_dim, Q) * delta_max + F(dim) * (delta_max ** 2)

    # Rescaling factor: exp(b * (W - n * (a_shift - E_shift))) where E_shift = E_num / S_H!
    # Check: H_int_shift = H + E_shift * n, M = (W - H_int_shift) / W => H_int_shift = W - W*M.
    # Kernel computes ||exp((b*W/2)*(M - 1)) |e>||^2 = ||exp(-(b/2)*(H + E_shift*n)) |e>||^2 = exp(-b*(H + E_shift*n))!
    # Wait: CHECK THAT!!
    #   c_k = I_k(b*W/2) * exp(-b*W/2) => sum c_k T_k(M) = exp(b*W/2 * M - b*W/2) = exp(-b/2 * (W - W*M)) = exp(-b/2 * (H + E_shift*n))!
    #   So ||y||^2 = <e | exp(-b * (H + E_shift*n)) | e>!
    #   And we want Tr(exp(-b * (H + a_shift*n))) = exp(b * n * (E_shift - a_shift)) * Tr(exp(-b * (H + E_shift*n)))!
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

    Z_lo = max(F(0), W_q - E_sq) * sc_lo
    Z_hi = (W_q + E_sq) * sc_hi
    WV_lo = max(F(0), WV_q - F(n) * E_sq) * sc_lo
    WV_hi = (WV_q + F(n) * E_sq) * sc_hi
    return (Z_lo, Z_hi), (WV_lo, WV_hi)


def main():
    t0 = time.monotonic()
    print("=== Pre-GPU 192/192 60-Digit Arb Containment Gate (Z AND Tr(V_n e^{-bH}), compressed & uncompressed) ===")
    # Test TWO off-center anchors with TIGHT Cholesky-certified E_num (L=4 for n=4..6):
    # negative D = -16/200 (-0.080) AND positive D = +25/200 (+0.125)!
    shifts_db = json.loads((DATA_DIR / "certified_open_cholesky_shifts.json").read_text())["anchors"]
    S_H = 200
    Q_bits = 88
    b1, b2 = 14, 22
    test_anchors = [
        (-16, F(14557, 10000)),  # D = -0.080
        (+25, F(13202, 10000)),  # D = +0.125
    ]

    records = []
    pass_count = 0
    total_checks = 0

    with tempfile.TemporaryDirectory() as td:
        for p_D, a_shift in test_anchors:
            # Exact Cholesky-certified L=4 shift valid for ALL n >= 4 (n = 4, 5, 6)!
            E_num = int(shifts_db[str(p_D)]["L4"]["E_num"])
            E_max_num = S_H + max(0, p_D)
            for n in (4, 5, 6):
                W = int(math.ceil((E_max_num + E_num) * n / (2 * S_H)))
                K, c1, c2, tr1, tr2 = build_cheb_coeffs_2p64(b1, b2, W)
                cf = Path(td) / f"c_{p_D}_{n}.txt"
                cf.write_text("\n".join(f"{a} {b}" for a, b in zip(c1, c2)) + "\n")
                for s_idx, seam in enumerate(SEAMS):
                    # Exact 60-digit Arb ground truth for BOTH b1 and b2
                    arb_Z1, arb_V1 = arb_exact_Z_and_WV(n, seam, p_D, S_H, b1, a_shift)
                    arb_Z2, arb_V2 = arb_exact_Z_and_WV(n, seam, p_D, S_H, b2, a_shift)
                    for mode in ("comp", "uncomp"):
                        cmd = [str(CPU_BIN), str(n), str(s_idx), str(p_D), str(S_H),
                               str(E_num), str(W), str(K), str(Q_bits), str(cf), "--threads", "4"]
                        if mode == "uncomp":
                            cmd.append("--uncompressed")
                        res = subprocess.run(cmd, capture_output=True, text=True, check=True)
                        m = re.search(r"W1=(\d+)\s+WV1=(\d+)\s+W2=(\d+)\s+WV2=(\d+)", res.stdout)
                        require(m is not None, f"Parse fail: {res.stdout}")
                        W1, WV1, W2, WV2 = (int(m.group(i)) for i in (1, 2, 3, 4))
                        require(W1 > 0 and W2 > 0, f"Zero W1/W2: {W1}, {W2}")

                        (Z1_lo, Z1_hi), (V1_lo, V1_hi) = enclose_Z_and_WV_exact(
                            W1, WV1, n, seam, p_D, S_H, E_num, W, K, Q_bits, b1, a_shift, tr1)
                        (Z2_lo, Z2_hi), (V2_lo, V2_hi) = enclose_Z_and_WV_exact(
                            W2, WV2, n, seam, p_D, S_H, E_num, W, K, Q_bits, b2, a_shift, tr2)

                        def arb_in(ball, lo_q, hi_q):
                            fl.ctx.dps = 60
                            lo_a = fl.arb(lo_q.numerator) / fl.arb(lo_q.denominator)
                            hi_a = fl.arb(hi_q.numerator) / fl.arb(hi_q.denominator)
                            return bool(lo_a.upper() < ball.lower() and ball.upper() < hi_a.lower())

                        ok_Z1 = arb_in(arb_Z1, Z1_lo, Z1_hi)
                        ok_V1 = arb_in(arb_V1, V1_lo, V1_hi)
                        ok_Z2 = arb_in(arb_Z2, Z2_lo, Z2_hi)
                        ok_V2 = arb_in(arb_V2, V2_lo, V2_hi)
                        require(ok_Z1 and ok_V1 and ok_Z2 and ok_V2, (
                            f"ARB FAIL D={p_D}/{S_H} n={n} {seam} {mode}: {ok_Z1},{ok_V1},{ok_Z2},{ok_V2}\n"
                            f"  Z1={arb_Z1} vs [{float(Z1_lo)},{float(Z1_hi)}]\n"
                            f"  V1={arb_V1} vs [{float(V1_lo)},{float(V1_hi)}]\n"
                            f"  Z2={arb_Z2} vs [{float(Z2_lo)},{float(Z2_hi)}]\n"
                            f"  V2={arb_V2} vs [{float(V2_lo)},{float(V2_hi)}]"
                        ))
                        pass_count += 4
                        total_checks += 4
                        records.append({
                            "p_D": p_D, "S_H": S_H, "n": n, "seam": seam, "mode": mode,
                            "rad_Z1": float((Z1_hi - Z1_lo) / 2), "rad_V1": float((V1_hi - V1_lo) / 2),
                            "rad_Z2": float((Z2_hi - Z2_lo) / 2), "rad_V2": float((V2_hi - V2_lo) / 2),
                            "all_4_contained": True,
                        })
            print(f"  D={p_D:+d}/{S_H}: 96/96 sub-checks for this anchor? -> running total {pass_count}/{total_checks} PASS!", flush=True)

        # 11 Negative CLI Tests (including narrowing, spectral-envelope, & divisor-overflow bounds)
        neg_tests = [
            (["--badflag"], "unknown flag"),
            (["3", "0", "0", "200", "400", "8", "50", "84", "x.txt"], "n<4"),
            (["4", "4", "0", "200", "400", "8", "50", "84", "x.txt"], "seam=4"),
            (["4", "0", "0", "201", "400", "8", "50", "84", "x.txt"], "odd S_H"),
            (["4", "0", "abc", "200", "400", "8", "50", "84", "x.txt"], "non-int p_D"),
            (["4", "0", "0", "200", "400", "8", "50", "100", "x.txt"], "Q_bits>96"),
            (["4", "0", "0", "200", "400", "8", "50", "84", "/nonexistent_coeff.txt"], "missing coeff"),
            (["4", "0", "4294967296", "200", "400", "8", "50", "84", "x.txt"], "narrowing p_D"),
            (["4", "0", "0", "200", "4294967296", "8", "50", "84", "x.txt"], "narrowing E_num"),
            (["4", "0", "0", "200", "100000", "6", "92", "88", "x.txt"], "spectral envelope violation"),
            (["4", "0", "0", "2000", "400", "2500000", "50", "84", str(cf)], "divisor overflow S_H*W >= 2^32"),
        ]
        neg_res = []
        for args, desc in neg_tests:
            r = subprocess.run([str(CPU_BIN)] + args, capture_output=True, text=True)
            require(r.returncode != 0, f"Negative CLI test failed to reject: {desc}")
            neg_res.append({"desc": desc, "returncode": r.returncode})

    out = {
        "total_arb_checks": total_checks,
        "arb_pass_count": pass_count,
        "all_arb_pass": (pass_count == total_checks == 192),
        "negative_cli_tests": neg_res,
        "max_rad_Z2": max(r["rad_Z2"] for r in records),
        "max_rad_V2": max(r["rad_V2"] for r in records),
        "records": records,
        "elapsed_s": round(time.monotonic() - t0, 2),
    }
    (DATA_DIR / "preflight_c2_arb_report.json").write_text(json.dumps(out, indent=2))
    print(f"[ALL PASS] {pass_count}/{total_checks} 60-digit Arb containments (Z & Tr(V e^-bH), D=-0.080 & +0.125, comp+uncomp) + {len(neg_res)}/{len(neg_res)} negative CLI tests in {out['elapsed_s']}s!")


if __name__ == "__main__":
    main()
