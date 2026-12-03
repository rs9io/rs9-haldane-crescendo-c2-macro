#!/usr/bin/env python3
"""
Build the complete 18-anchor Option C Wing Manifest (S_H in {200, 400}, uniform b = (14, 22), Q_bits = 88)
from already-certified exact int64 Cholesky shifts (data/certified_open_cholesky_shifts.json)
and pre-computed 60-digit Arb Chebyshev coefficient tables (data/cheb_coeffs_c2/).

Locked Coupled (r_s = 4, r_t = 8) Wing Anchors:
  - Negative wing (8 anchors, [-0.150, -0.110], stitching onto Option B's -0.100):
      (-30,200), (-59,400), (-29,200), (-28,200), (-27,200), (-26,200), (-24,200), (-22,200)
  - Positive wing (10 anchors, [+0.165, +0.250], stitching onto Option B's +0.150):
      (33,200), (36,200), (39,200), (42,200), (44,200), (46,200), (47,200), (48,200), (49,200), (50,200)
"""
from __future__ import annotations

import hashlib
import importlib
import json
import math
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
COEFF_DIR = DATA_DIR / "cheb_coeffs_c2"
sys.path.insert(0, str(ROOT / "scripts"))

m18 = importlib.import_module("18_build_cheb_manifest")

Q_BITS = 88
B1, B2 = 14, 22

NEG_WING_SPEC = [
    (-30, 200), (-59, 400), (-29, 200), (-28, 200),
    (-27, 200), (-26, 200), (-24, 200), (-22, 200),
]
POS_WING_SPEC = [
    (33, 200), (36, 200), (39, 200), (42, 200), (44, 200),
    (46, 200), (47, 200), (48, 200), (49, 200), (50, 200),
]


def anchor_id(p_D: int, S_H: int) -> str:
    return f"{p_D:+d}_{S_H}"


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def main() -> None:
    t0 = time.monotonic()
    shifts_db = json.loads((DATA_DIR / "certified_open_cholesky_shifts.json").read_text())["anchors"]
    opt_b_manifest = json.loads((DATA_DIR / "c2_job_manifest.json").read_text())

    coeff_cache: dict[int, dict] = {}
    for anc in opt_b_manifest["anchors"].values():
        for entry in anc["by_n"].values():
            W = int(entry["W"])
            if W not in coeff_cache:
                coeff_cache[W] = {
                    "K": int(entry["K"]),
                    "coeff_file": entry["coeff_file"],
                    "coeff_sha256": entry["coeff_sha256"],
                    "trunc1_str": entry["trunc1_str"],
                    "trunc2_str": entry["trunc2_str"],
                }

    COEFF_DIR.mkdir(parents=True, exist_ok=True)
    new_W_count = 0
    anchors_out = {}

    for p_D, S_H in NEG_WING_SPEC + POS_WING_SPEC:
        aid = anchor_id(p_D, S_H)
        sh_key = f"{p_D}_{S_H}" if S_H != 200 else str(p_D)
        if sh_key not in shifts_db:
            raise RuntimeError(f"Missing Cholesky shift for {sh_key}!")
        s_entry = shifts_db[sh_key]
        E_num_L4 = int(s_entry["L4"]["E_num"])
        E_num_L7 = int(s_entry["L7"]["E_num"])
        E_max_num = S_H + max(0, p_D)
        by_n = {}
        for n in range(4, 15):
            E_num = E_num_L4 if n <= 6 else E_num_L7
            W = int(math.ceil((E_max_num + E_num) * n / (2 * S_H)))
            if (E_max_num + E_num) * n > 2 * W * S_H:
                raise RuntimeError(f"Spectral diameter exceeded 2*W at {aid}, n={n}")
            if W not in coeff_cache:
                K, c1, c2, tr1, tr2 = m18.build_coeffs_for_W(W)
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
                new_W_count += 1
                print(f"  [NEW W={W}] K={K}, file={fname}", flush=True)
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
        anchors_out[aid] = {
            "anchor_id": aid,
            "p_D": p_D,
            "S_H": S_H,
            "D": p_D / S_H,
            "E_num_L4": E_num_L4,
            "E_num_L7": E_num_L7,
            "by_n": by_n,
        }

    manifest = {
        "Q_bits": Q_BITS,
        "b1": B1,
        "b2": B2,
        "order_neg_wing": [anchor_id(p, s) for p, s in NEG_WING_SPEC],
        "order_pos_wing": [anchor_id(p, s) for p, s in POS_WING_SPEC],
        "unique_W_files": len(coeff_cache),
        "new_W_files": new_W_count,
        "anchors": anchors_out,
    }
    out_path = DATA_DIR / "c2_option_c_wings_manifest.json"
    out_path.write_text(json.dumps(manifest, indent=2) + "\n")
    print(
        f"[OK] Built {out_path} (18 Option C wing anchors: 8 neg + 10 pos, {new_W_count} new W tables, "
        f"W range {min(coeff_cache)}..{max(coeff_cache)}, max K={max(v['K'] for v in coeff_cache.values())}) "
        f"in {time.monotonic() - t0:.2f}s!",
        flush=True,
    )


if __name__ == "__main__":
    main()
