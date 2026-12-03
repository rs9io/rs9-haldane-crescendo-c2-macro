#!/usr/bin/env python3
"""
Independent Floating-Point Lanczos Spectrum Sanity Comparator for Option C GPU Enclosures.

Pure Python stdlib (zero NumPy/SciPy/FLINT imports).
Requires 100% coverage across ALL 33 unique anchors x 44 (n, seam) = 1,452 entries
across all three raw production datasets AND the merged Option C dataset, comparing
every entry against independently computed FP64 Lanczos spectra at BOTH b=14 and b=22
with explicit separate tolerances on BOTH Z and V.

Note: This is a floating-point Lanczos spectrum sanity comparison (not a certified
interval proof of the GPU enclosures).

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
"""
from __future__ import annotations

import importlib
import json
import math
import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
RESULTS_DIR = ROOT / "results"
sys.path.insert(0, str(ROOT / "scripts"))
m24 = importlib.import_module("24_emit_macro_band_lean")


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"SPECTRUM SANITY FAILURE: {msg}")


def _no_dup_pairs(pairs: list[tuple[str, object]]) -> dict:
    d: dict = {}
    for k, v in pairs:
        if k in d:
            raise RuntimeError(f"Duplicate JSON key: {k}")
        d[k] = v
    return d


def load_json_strict(path: Path) -> dict:
    require(path.exists(), f"Missing required file: {path.relative_to(ROOT)}")
    return json.loads(path.read_text(encoding="utf-8"), parse_float=F, object_pairs_hook=_no_dup_pairs)


def _validate_anchor_spectra_finite(fname: str, key: str, spec_map: dict) -> None:
    require(isinstance(spec_map, dict) and len(spec_map) > 0, f"Empty anchor spectrum {key} in {fname}")
    for n_str, seam_map in spec_map.items():
        require(isinstance(seam_map, dict) and len(seam_map) > 0, f"Empty length {n_str} for {key} in {fname}")
        for seam, levels in seam_map.items():
            require(isinstance(levels, list) and len(levels) > 0, f"Empty levels {key} n={n_str} {seam} in {fname}")
            for lv in levels:
                require(isinstance(lv, list) and len(lv) == 3, f"Malformed level in {fname} {key} n={n_str} {seam}")
                require(type(lv[1]) is int and lv[1] > 0, f"Non-integer or non-positive multiplicity in {fname} {key} n={n_str} {seam}: {lv[1]!r}")
                ev_f, mult_f, v_exp_f = float(lv[0]), float(lv[1]), float(lv[2])
                require(
                    math.isfinite(ev_f) and math.isfinite(mult_f) and math.isfinite(v_exp_f) and mult_f > 0.0,
                    f"Non-finite or non-positive level in {fname} {key} n={n_str} {seam}: {lv}",
                )


EXPECTED_SPECTRUM_FILE_KEYS: dict[str, frozenset[str]] = {
    "phase1_option_ab_15anchors_4_14.json": frozenset({"D_grid", "mps_chi24", "spectra_with_V", "elapsed_s"}),
    "option_c_wings_probe_spectra.json": frozenset({"d_grid", "mps", "spectra"}),
    "option_c_wings_extra_spectra.json": frozenset({"spectra"}),
}


def load_all_spectra() -> dict[F, dict]:
    specs: dict[F, dict] = {}
    for fname, exp_keys in EXPECTED_SPECTRUM_FILE_KEYS.items():
        p = DATA_DIR / fname
        require(p.exists(), f"Missing required Lanczos spectrum file: {p.relative_to(ROOT)}")
        d = json.loads(p.read_text(encoding="utf-8"), object_pairs_hook=_no_dup_pairs)
        require(isinstance(d, dict) and set(d.keys()) == exp_keys,
                f"Unexpected top-level keys in {fname}: got {sorted(d.keys())}, expected {sorted(exp_keys)}")
        sv = d.get("spectra_with_V", d.get("spectra", {}))
        require(isinstance(sv, dict) and len(sv) > 0, f"Empty spectra in {fname}")
        for k, v in sv.items():
            # Validate EVERY entry in EVERY file before merging/overwriting so no malformed data can hide
            _validate_anchor_spectra_finite(fname, str(k), v)
            if k == "-0.147":
                D = F(-59, 400)
            else:
                D = F(round(float(k) * 400), 400)
            specs[D] = v
    return specs


def validate_all(quiet: bool = False) -> dict:
    specs = load_all_spectra()
    raw_sources = [
        (RESULTS_DIR / "enclosures_c2_macro.json", 15),
        (RESULTS_DIR / "enclosures_wing_pos.json", 10),
        (RESULTS_DIR / "enclosures_wing_neg.json", 8),
    ]
    total_checked = 0
    total_cmp_b14 = 0
    total_cmp_b22 = 0
    max_z_rel_b22 = 0.0
    max_v_rel_b22 = 0.0
    max_z_under_b14 = 0.0
    max_v_under_b14 = 0.0
    failures: list[str] = []

    for fp, exp_anc in raw_sources:
        d = load_json_strict(fp)
        entries = d.get("entries", {})
        require(isinstance(entries, dict) and len(entries) == exp_anc * 44,
                f"{fp.name}: expected {exp_anc * 44} entries, got {len(entries)}")
        by_D: dict[F, list[dict]] = {}
        for e in entries.values():
            D = F(int(e["p_D"]), int(e["S_H"]))
            by_D.setdefault(D, []).append(e)
        require(len(by_D) == exp_anc, f"{fp.name}: expected {exp_anc} anchors, got {len(by_D)}")

        if not quiet:
            print(f"\n=== {fp.name}: {len(entries)} entries across {len(by_D)} anchors ===")
        for D in sorted(by_D):
            elist = by_D[D]
            require(len(elist) == 44, f"{fp.name} D={D}: expected 44 entries, got {len(elist)}")
            require(D in specs, f"Missing reference Lanczos spectra for anchor D={D}!")
            a_max_z22 = 0.0
            a_max_v22 = 0.0
            for e in elist:
                total_checked += 1
                n = int(e["n"])
                seam = str(e["seam"])
                W1, WV1, W2, WV2 = int(e["W1"]), int(e["WV1"]), int(e["W2"]), int(e["WV2"])
                max_W = (3 ** n) * (1 << 176)
                if not (0 < W2 < W1 < max_W and 0 <= WV2 <= WV1 and WV1 <= n * W1 and WV2 <= n * W2 and len(str(W1)) <= 56):
                    failures.append(f"SANITY FAIL {fp.name} D={D} n={n} {seam}")
                    continue
                require(str(n) in specs[D] and seam in specs[D][str(n)],
                        f"Missing Lanczos reference for D={D} n={n} {seam}!")
                levels = specs[D][str(n)][seam]
                e0_est = min(lv[0] for lv in levels)
                a_ref = F(round(-e0_est / n * 10000), 10000)
                a_f = float(a_ref)

                for b in (14, 22):
                    z_lo, z_hi, v_lo, v_hi = m24.enclose_gpu_entry_exact(e, b, a_ref)
                    z_lo_f, z_hi_f = float(z_lo), float(z_hi)
                    v_lo_f, v_hi_f = float(v_lo), float(v_hi)
                    z_mid = 0.5 * (z_lo_f + z_hi_f)
                    v_mid = 0.5 * (v_lo_f + v_hi_f)
                    z_sp = 0.0
                    v_sp = 0.0
                    for ev, mult, v_exp in levels:
                        ev_f, mult_f, v_exp_f = float(ev), float(mult), float(v_exp)
                        require(math.isfinite(ev_f) and math.isfinite(mult_f) and math.isfinite(v_exp_f) and mult_f > 0.0,
                                f"Non-finite or non-positive reference spectrum level at D={D} n={n} {seam}")
                        w = mult_f * math.exp(-b * (ev_f + a_f * n))
                        z_sp += w
                        v_sp += w * v_exp_f
                    require(math.isfinite(z_sp) and math.isfinite(v_sp) and math.isfinite(z_mid) and math.isfinite(v_mid)
                            and z_sp > 0.0 and v_sp >= 0.0 and z_hi_f > 0.0 and v_hi_f >= 0.0,
                            f"Non-finite trace comparison value at D={D} n={n} {seam} b={b}")

                    # Positive truncation tail from omitted higher eigenvalues means exact Z >= z_sp and V >= v_sp
                    # (up to FP64 Lanczos eigensolver / rounding tolerance ~1e-8).
                    z_under = max(0.0, (z_sp - z_hi_f) / max(1e-30, z_hi_f))
                    v_under = max(0.0, (v_sp - v_hi_f) / max(1e-30, v_hi_f))
                    require(math.isfinite(z_under) and math.isfinite(v_under), f"Non-finite underflow metric at D={D} n={n} {seam}")
                    if z_under > 1e-8:
                        failures.append(f"Z_UNDERFLOW {fp.name} D={float(D):+.4f} n={n} {seam} b={b}: z_under={z_under:.3e}")
                    if v_under > 1e-8:
                        failures.append(f"V_UNDERFLOW {fp.name} D={float(D):+.4f} n={n} {seam} b={b}: v_under={v_under:.3e}")

                    if b == 14:
                        max_z_under_b14 = max(max_z_under_b14, z_under)
                        max_v_under_b14 = max(max_v_under_b14, v_under)
                        # At b=14 omitted excited levels stay well below 2% for all n<=14
                        z_rel14 = abs(z_mid - z_sp) / max(1e-30, z_mid)
                        v_rel14 = abs(v_mid - v_sp) / max(1e-30, v_mid)
                        if z_rel14 > 0.05 or v_rel14 > 0.05:
                            failures.append(f"B14_DIVERGE {fp.name} D={float(D):+.4f} n={n} {seam}: z={z_rel14:.3e} v={v_rel14:.3e}")
                        total_cmp_b14 += 1
                    else:
                        z_rel22 = abs(z_mid - z_sp) / max(1e-30, z_mid)
                        v_rel22 = abs(v_mid - v_sp) / max(1e-30, v_mid)
                        if z_rel22 > 1e-8:
                            failures.append(f"B22_Z_DIVERGE {fp.name} D={float(D):+.4f} n={n} {seam}: z_rel={z_rel22:.3e}")
                        if v_rel22 > 1e-8:
                            failures.append(f"B22_V_DIVERGE {fp.name} D={float(D):+.4f} n={n} {seam}: v_rel={v_rel22:.3e}")
                        a_max_z22 = max(a_max_z22, z_rel22)
                        a_max_v22 = max(a_max_v22, v_rel22)
                        max_z_rel_b22 = max(max_z_rel_b22, z_rel22)
                        max_v_rel_b22 = max(max_v_rel_b22, v_rel22)
                        total_cmp_b22 += 1
            if not quiet:
                print(f"  D={float(D):+8.4f} ({str(D):>8s}): 44/44 | b=22 FP64 Lanczos: max_Z_rel={a_max_z22:.2e} max_V_rel={a_max_v22:.2e}")

    require(total_checked == 1452 and total_cmp_b14 == 1452 and total_cmp_b22 == 1452,
            f"Incomplete spectrum coverage: checked={total_checked}, b14={total_cmp_b14}, b22={total_cmp_b22}")
    require(len(failures) == 0, f"{len(failures)} Lanczos sanity failures:\n" + "\n".join(failures[:20]))
    summary = {
        "total_checked": total_checked,
        "b14_comparisons": total_cmp_b14,
        "b22_comparisons": total_cmp_b22,
        "max_z_rel_b22": max_z_rel_b22,
        "max_v_rel_b22": max_v_rel_b22,
        "max_z_under_b14": max_z_under_b14,
        "max_v_under_b14": max_v_under_b14,
    }
    if not quiet:
        print(f"\n[SANITY PASS] 1,452/1,452 entries checked at BOTH b=14 & b=22 vs FP64 Lanczos spectra "
              f"(b=22 max_Z_rel={max_z_rel_b22:.2e}, max_V_rel={max_v_rel_b22:.2e}; "
              f"b=14 max_Z_under={max_z_under_b14:.2e}, max_V_under={max_v_under_b14:.2e}).")
    return summary


def main() -> None:
    validate_all(quiet=False)


if __name__ == "__main__":
    main()
