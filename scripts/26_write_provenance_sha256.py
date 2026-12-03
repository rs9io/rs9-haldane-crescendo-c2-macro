#!/usr/bin/env python3
"""
Deterministic Pinned SHA-256 Release Inventory Manifest Generator (PROVENANCE_SHA256.json).

Hashes the complete release inventory: C++/CUDA engines, production runners,
certificate builders, verifiers, manifests, Cholesky shift summary, all 13
Chebyshev coefficient tables, reference Lanczos spectra, raw & merged GPU
enclosures, Arb & Bloch receipts, all Vast.ai billing receipts, Lake lockfiles,
all Lean 4 and vendored Lean sources, verify_all.sh, and the public report.

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

REQUIRED_SCRIPTS = (
    "scripts/chebyshev_enclose_c2_cpu.cpp",
    "scripts/chebyshev_enclose_c2_cuda.cu",
    "scripts/12_preflight_c2_arb_and_parity.py",
    "scripts/13_certify_open_cholesky_shifts.py",
    "scripts/18_build_cheb_manifest.py",
    "scripts/18b_build_option_c_wings_manifest.py",
    "scripts/22_build_mps_chord_certs.py",
    "scripts/23_n12_bloch_crosscheck.py",
    "scripts/24_emit_macro_band_lean.py",
    "scripts/25_validate_gpu_vs_spectra.py",
    "scripts/26_write_provenance_sha256.py",
    "scripts/27_merge_option_c_deliverables.py",
    "scripts/vast_run_c2_macro.py",
    "scripts/vast_run_option_c_wings.py",
    "scripts/vast_execute_c2_macro.py",
    "scripts/vast_execute_option_c_wing.py",
    "scripts/verify_c2_macro_all.py",
)

REQUIRED_DATA = (
    "data/certified_open_cholesky_shifts.json",
    "data/c2_job_manifest.json",
    "data/c2_option_c_wings_manifest.json",
    "data/mps_chord_certs_all32.json",
    "data/macro_band_filter_certs.json",
    "data/preflight_c2_arb_report.json",
    "data/phase1_option_ab_15anchors_4_14.json",
    "data/option_c_wings_probe_spectra.json",
    "data/option_c_wings_extra_spectra.json",
)

REQUIRED_RESULTS = (
    "results/enclosures_c2_macro.json",
    "results/enclosures_wing_neg.json",
    "results/enclosures_wing_pos.json",
    "results/enclosures_c2_option_c.json",
    "results/n10_bloch_crosscheck.json",
    "results/n12_bloch_crosscheck_opt_b.json",
    "results/n12_bloch_crosscheck_neg30.json",
    "results/n12_bloch_crosscheck_pos33.json",
    "results/n12_bloch_crosscheck_pos50.json",
    "results/vast_billing_receipt.json",
    "results/vast_billing_receipt_option_b.json",
    "results/vast_billing_receipt_wing_pos.json",
    "results/vast_billing_receipt_wing_neg.json",
    "results/vast_billing_receipt_wing_neg_aborted_hwfault.json",
    "results/leanchecker_fresh_receipt.json",
)

REQUIRED_LEAN_ROOT_AND_LOCKS = (
    "lean/lakefile.toml",
    "lean/lake-manifest.json",
    "lean/lean-toolchain",
    "lean/HaldaneMacroBand.lean",
    "lean/scripts/audit_axioms.lean",
    "lean/scripts/replay_root.lean",
    "verify_all.sh",
    "2026-12-02_HALDANE_MACRO_BAND_REPORT.md",
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def collect_expected_files() -> list[Path]:
    paths: list[Path] = []
    for rel in (*REQUIRED_SCRIPTS, *REQUIRED_DATA, *REQUIRED_RESULTS, *REQUIRED_LEAN_ROOT_AND_LOCKS):
        p = ROOT / rel
        if not p.exists():
            raise RuntimeError(f"Missing required release artifact: {rel}")
        paths.append(p)

    # Optional fresh leanchecker receipt (included automatically once generated)
    lc_rec = ROOT / "results/leanchecker_fresh_receipt.json"
    if lc_rec.exists():
        paths.append(lc_rec)

    coeff_dir = ROOT / "data" / "cheb_coeffs_c2"
    coeff_files = sorted(coeff_dir.glob("*.txt"))
    if len(coeff_files) != 13:
        raise RuntimeError(f"Expected 13 Chebyshev coefficient tables, found {len(coeff_files)}")
    paths.extend(coeff_files)

    lean_pkg = ROOT / "lean" / "HaldaneMacroBand"
    paths.extend(sorted(lean_pkg.rglob("*.lean")))

    vendor_pkg = ROOT / "lean" / "vendor"
    for p in sorted(vendor_pkg.rglob("*")):
        if ".lake" in p.parts or not p.is_file():
            continue
        if p.suffix == ".lean" or p.name in {"lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain"}:
            paths.append(p)

    uniq = sorted({p.resolve() for p in paths}, key=lambda x: x.relative_to(ROOT).as_posix())
    return uniq


def main() -> None:
    files = collect_expected_files()
    manifest = {
        "schema": "rs9-haldane-macro-band-provenance-v2",
        "count": len(files),
        "files": {p.relative_to(ROOT).as_posix(): sha256_file(p) for p in files},
    }
    out = ROOT / "PROVENANCE_SHA256.json"
    out.write_text(json.dumps(manifest, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    print(f"[OK] Wrote {out.name} with {len(files)} SHA-256 entries.")


if __name__ == "__main__":
    main()
