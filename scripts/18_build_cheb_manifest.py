#!/usr/bin/env python3
"""
Pre-compute exact 60-decimal-digit Arb Chebyshev coefficients floor(2^64 * c_k(b*W/2))
and rigorous Bessel truncation tails for ALL 15 snapped S_H = 200 anchors of Option B
([-0.100, +0.150], with Option A [-0.050, +0.050] as the exact 5-anchor first batch!),
across n = 4..14 at uniform b = (14, 22), Q_bits = 88, using exact Cholesky-certified E_num!

Outputs:
  - data/cheb_coeffs_c2/c_W{W}_K{K}_b14_22.txt   (deduplicated by W!)
  - data/c2_job_manifest.json                    (exact immutable parameters + SHA-256 digests)
"""
from __future__ import annotations

import hashlib
import json
import math
import time
from fractions import Fraction as F
from pathlib import Path
import flint as fl

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
COEFF_DIR = DATA_DIR / "cheb_coeffs_c2"

S_H = 200
Q_BITS = 88
B1, B2 = 14, 22

# Exact execution order: Option A (5 anchors) FIRST, then Option B wings (10 anchors)!
ORDER_OPTION_A = [0, -5, 5, -10, 10]
ORDER_OPTION_B_WINGS = [15, 20, 23, 25, 28, 30, -13, -16, -18, -20]


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def build_coeffs_for_W(W: int):
    fl.ctx.dps = 60
    scale = fl.arb(1 << 64)
    z_max = fl.arb(max(B1, B2) * W) / fl.arb(2)
    # Start K safely above z_max so I_k(z) is strictly in its exponential decay regime!
    K = max(20, int(math.ceil(float(z_max) * 1.15)))
    if K % 2 == 1:
        K += 1
    while True:
        # python-flint: z.bessel_i(n, scaled=True) computes I_n(z) * exp(-z)!
        val = (fl.arb(2) * z_max.bessel_i(K + 1, scaled=True)).upper()
        ratio_max = float((z_max / fl.arb(2 * (K + 2))).upper())
        if float(val) < 1e-26 and ratio_max < 0.5:
            break
        K += 2

    def coeffs_for(b_val: int):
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
                    f"Exact floor check failed at W={W}, b={b_val}, k={k}")
            cs.append(max(0, lo_int))
        # Independent sanity check: sum_{k=0}^K c_k = 1 - tail (since exp(z*(1 - 1)) = 1)!
        s_rat = sum(cs) / (1 << 64)
        require(0.999999999999 < s_rat <= 1.0, f"Chebyshev sum sanity failed at W={W}, b={b_val}: sum={s_rat}")
        ratio = float((z / fl.arb(2 * (K + 2))).upper())
        require(0.0 < ratio < 0.5, f"K={K} too small for W={W}, b={b_val}: ratio={ratio}")
        t_first_f = float((fl.arb(2) * z.bessel_i(K + 1, scaled=True)).upper())
        require(t_first_f >= 0.0, f"Negative Bessel tail bound: {t_first_f}")
        trunc_ub = F(max(t_first_f * 1.05, 1e-34)).limit_denominator(10**38) / (1 - F(ratio + 1e-6).limit_denominator(10**6))
        require(trunc_ub > 0, f"Non-positive trunc_ub: {trunc_ub}")
        return cs, trunc_ub

    c1, tr1 = coeffs_for(B1)
    c2, tr2 = coeffs_for(B2)
    return K, c1, c2, tr1, tr2


def main() -> None:
    t0 = time.monotonic()
    shifts_db = json.loads((DATA_DIR / "certified_open_cholesky_shifts.json").read_text())["anchors"]
    COEFF_DIR.mkdir(parents=True, exist_ok=True)

    coeff_cache: dict[int, dict] = {}
    anchors_out = {}

    for p_D in ORDER_OPTION_A + ORDER_OPTION_B_WINGS:
        s_entry = shifts_db[str(p_D)]
        E_num_L4 = int(s_entry["L4"]["E_num"])
        E_num_L7 = int(s_entry["L7"]["E_num"])
        E_max_num = S_H + max(0, p_D)
        by_n = {}
        for n in range(4, 15):
            E_num = E_num_L4 if n <= 6 else E_num_L7
            W = int(math.ceil((E_max_num + E_num) * n / (2 * S_H)))
            # Strict validity check: spectral diameter = (E_max + E_shift)*n <= 2*W
            require((E_max_num + E_num) * n <= 2 * W * S_H, f"Spectral diameter exceeded for p_D={p_D}, n={n}")
            if W not in coeff_cache:
                K, c1, c2, tr1, tr2 = build_coeffs_for_W(W)
                fname = f"c_W{W}_K{K}_b{B1}_{B2}.txt"
                payload = ("\n".join(f"{a} {b}" for a, b in zip(c1, c2)) + "\n").encode("ascii")
                (COEFF_DIR / fname).write_bytes(payload)
                coeff_cache[W] = {
                    "K": K,
                    "coeff_file": fname,
                    "coeff_sha256": sha256_bytes(payload),
                    "trunc1_str": f"{tr1.numerator}/{tr1.denominator}",
                    "trunc2_str": f"{tr2.numerator}/{tr2.denominator}",
                }
            cc = coeff_cache[W]
            by_n[str(n)] = {
                "n": n,
                "E_num": E_num,
                "E_max_num": E_max_num,
                "W": W,
                "K": cc["K"],
                "coeff_file": cc["coeff_file"],
                "coeff_sha256": cc["coeff_sha256"],
                "trunc1_str": cc["trunc1_str"],
                "trunc2_str": cc["trunc2_str"],
            }
        anchors_out[str(p_D)] = {
            "p_D": p_D,
            "D": p_D / S_H,
            "E_num_L4": E_num_L4,
            "E_num_L7": E_num_L7,
            "by_n": by_n,
        }

    manifest = {
        "S_H": S_H,
        "Q_bits": Q_BITS,
        "b1": B1,
        "b2": B2,
        "order_option_a": ORDER_OPTION_A,
        "order_option_b_wings": ORDER_OPTION_B_WINGS,
        "unique_W_files": len(coeff_cache),
        "anchors": anchors_out,
    }
    out_path = DATA_DIR / "c2_job_manifest.json"
    out_path.write_text(json.dumps(manifest, indent=2))
    print(f"[OK] Generated {len(coeff_cache)} exact 60-digit Arb coefficient tables + {out_path} in {time.monotonic() - t0:.2f}s!")
    print(f"     W range: {min(coeff_cache)}..{max(coeff_cache)}, max K = {max(v['K'] for v in coeff_cache.values())}")


if __name__ == "__main__":
    main()
