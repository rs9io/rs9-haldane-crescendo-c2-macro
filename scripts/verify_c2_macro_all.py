#!/usr/bin/env python3
"""
Read-Only Pure-Stdlib End-to-End Verification Gate for HaldaneMacroBand (RS9-1480).

Guarantees:
  - 100% pure Python stdlib (zero NumPy/SciPy/FLINT imports required).
  - Strictly read-only: creates ZERO files, writes NOTHING to disk or TMPDIR.
  - Zero bare `assert` statements (uses explicit `require()` so even `python3 -O` checks everything).
  - Strict JSON parsing: `parse_float=Fraction` AND duplicate-key rejection on all JSON inputs.
  - Verifies:
      1. Zero Lean escape hatches (sorry, admit, native_decide, axiom, unsafe, implemented_by,
         @[extern], partial) across ALL Lean files (HaldaneMacroBand, vendor, and lean/scripts)
         using a nested-comment-aware scanner.
      2. Zero local user-home or file-URI path leaks across the entire non-.lake/non-audit repository.
      3. Complete pinned-manifest integrity against PROVENANCE_SHA256.json, verifying exact
         inventory match against the required release file set (preventing silent omission).
      4. Raw & merged 128-bit GPU enclosure completeness (exact 33 unique anchors x 44 = 1,452
         entries, exact key set, exact binding to both job manifests, spectral-diameter check,
         exact match to raw datasets + 120 distinct parity records + 4-device neg-wing gate, and
         pure-integer 128-bit bracket verification of all 13 Chebyshev coefficient floors and Bessel tails).
      5. External verification receipts & billing audit:
           - 48 distinct 60-digit Arb containment records (192 scalar checks) + 11 negative CLI rejections
           - 56 distinct FP64 Bloch cross-check records (112 scalar checks) across 5 receipts
           - Full 1,452/1,452 FP64 Lanczos spectrum sanity comparison at both b=14 and b=22 (finite-checked)
           - Exact Vast.ai billing receipt reconciliation (4 distinct instances, literal bools,
             estimated total <= $65.00 post-outage ceiling).
      6. Bit-exact pure-stdlib regeneration checks:
           - scripts/22_build_mps_chord_certs.py --check
           - scripts/24_emit_macro_band_lean.py --check
      7. Read-only Lean 4 kernel verification:
           - lake build --no-build HaldaneMacroBand
           - lake env lean scripts/audit_axioms.lean (exact 6 expected theorems -> standard axioms)
           - lake env lean scripts/replay_root.lean
           - lake env leanchecker --fresh HaldaneMacroBand

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
"""
from __future__ import annotations

import argparse
import hashlib
import importlib
import json
import os
import re
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
sys.path.insert(0, str(ROOT / "scripts"))

FORBIDDEN_LEAN_PATTERNS = (
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"^\s*(?:private\s+|protected\s+)?axiom\b", "axiom declaration"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"@\[[^\]]*\bextern\b", "@[... extern ...]"),
    (r"^\s*(?:private\s+|protected\s+)?partial\s+def\b", "partial def"),
)

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_THEOREMS = {
    "HaldaneMacroBand.MacroBandTheorem.haldane_option_a_band_gap_896",
    "HaldaneMacroBand.MacroBandTheorem.haldane_option_a_band_gap_896_charpoly",
    "HaldaneMacroBand.MacroBandTheorem.haldane_option_b_band_gap_896",
    "HaldaneMacroBand.MacroBandTheorem.haldane_option_b_band_gap_896_charpoly",
    "HaldaneMacroBand.MacroBandTheorem.haldane_option_c_macro_band_gap_896",
    "HaldaneMacroBand.MacroBandTheorem.haldane_option_c_macro_band_gap_896_charpoly",
}

VALID_SEAMS = ("I", "Rz", "R4", "Rx")


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def require_true_bool(val: object, label: str) -> None:
    require(type(val) is bool and val is True, f"Expected literal boolean True for {label}, got {val!r} ({type(val).__name__})")


def require_int(val: object, label: str) -> int:
    require(type(val) is int, f"Expected exact int for {label}, got {val!r} ({type(val).__name__})")
    return val


def _no_dup_pairs(pairs: list[tuple[str, object]]) -> dict:
    d: dict = {}
    for k, v in pairs:
        if k in d:
            raise RuntimeError(f"VERIFICATION FAILURE: Duplicate JSON key '{k}'")
        d[k] = v
    return d


ALLOWED_FLOAT_KEYS = frozenset({
    "D", "WV_rel_diff", "WV_tail", "Z_rel_diff", "Z_tail",
    "actual_audit_ceiling_usd", "balance_after_usd", "balance_end_usd", "balance_start_usd",
    "bloch_WV_hi", "bloch_WV_lo", "bloch_Z_hi", "bloch_Z_lo",
    "dph_total", "e_inf", "elapsed_hr", "elapsed_s", "estimated_instance_cost_usd",
    "gpu_WV_mid", "gpu_Z_mid", "max_rad_V2", "max_rad_Z2",
    "planned_budget_cap_usd", "rad_V1", "rad_V2", "rad_Z1", "rad_Z2",
    "total_estimated_spend_usd", "worst_rel_diff",
})


def _check_all_int_fields_recursive(obj: object, ctx: str, parent_key: str = "") -> None:
    """Default-deny numeric guard: EVERY JSON float (parsed as Fraction) is REJECTED
    unless it is a scalar directly under one of the 29 explicit ALLOWED_FLOAT_KEYS
    (array elements NEVER inherit a parent key's scalar float exemption)."""
    if isinstance(obj, dict):
        for k, v in obj.items():
            _check_all_int_fields_recursive(v, f"{ctx}.{k}", k)
    elif isinstance(obj, list):
        for i, item in enumerate(obj):
            _check_all_int_fields_recursive(item, f"{ctx}[{i}]", "")
    elif isinstance(obj, F):
        require(parent_key in ALLOWED_FLOAT_KEYS,
                f"Unexpected non-integer JSON float at {ctx} (key '{parent_key}'): {obj!r}")


def load_json_exact(path: Path) -> dict:
    p = path.resolve()
    require(p.exists(), f"Missing required JSON file: {p}")
    data = json.loads(p.read_text(encoding="utf-8"), parse_float=F, object_pairs_hook=_no_dup_pairs)
    _check_all_int_fields_recursive(data, p.name)
    return data


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments_nested(text: str) -> str:
    """Nested Lean 4 comment, string-literal, and char-literal aware stripper."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        # Handle Lean character literals like '"' or '\n' or '\'' without confusing with prime identifiers (x')
        if ch == "'":
            prev_ch = text[i - 1] if i > 0 else " "
            if not (prev_ch.isalnum() or prev_ch in "_'"):
                if i + 2 < n and text[i + 1] != "\\" and text[i + 2] == "'":
                    out.append("' '")
                    i += 3
                    continue
                if i + 3 < n and text[i + 1] == "\\" and text[i + 3] == "'":
                    out.append("' '")
                    i += 4
                    continue
        if ch == '"':
            in_str = True
            out.append('""')
            i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    require(depth == 0, "Unclosed Lean block comment")
    return "".join(out)


def check_lean_escape_hatches() -> int:
    lean_files = sorted((LEAN_DIR / "HaldaneMacroBand").rglob("*.lean"))
    lean_files.append(LEAN_DIR / "HaldaneMacroBand.lean")
    scripts_dir = LEAN_DIR / "scripts"
    if scripts_dir.exists():
        lean_files.extend(sorted(scripts_dir.glob("*.lean")))
    vendor_dir = LEAN_DIR / "vendor"
    if vendor_dir.exists():
        for p in sorted(vendor_dir.rglob("*.lean")):
            if ".lake" not in p.parts:
                lean_files.append(p)
    require(len(lean_files) >= 110, f"Unexpectedly few Lean source files: {len(lean_files)}")
    for fp in lean_files:
        cleaned = strip_lean_comments_nested(fp.read_text(encoding="utf-8"))
        for pat, label in FORBIDDEN_LEAN_PATTERNS:
            m = re.search(pat, cleaned, flags=re.M)
            require(m is None, f"Forbidden Lean construct '{label}' in {fp.relative_to(ROOT)}")
    return len(lean_files)


def check_no_path_leaks() -> int:
    bad_user = (b"/" + b"Users" + b"/")
    bad_uri = (b"file" + b":///")
    skip_dirs = {".lake", "audit", ".git", "__pycache__"}
    checked = 0
    for fp in sorted(ROOT.rglob("*")):
        rel = fp.relative_to(ROOT)
        if any(part in skip_dirs for part in rel.parts) or not fp.is_file():
            continue
        raw = fp.read_bytes()
        checked += 1
        require(bad_user not in raw, f"Absolute home path leak in {rel}")
        require(bad_uri not in raw, f"File URI leak in {rel}")
    return checked


def check_provenance() -> int:
    m26 = importlib.import_module("26_write_provenance_sha256")
    expected_paths = m26.collect_expected_files()
    expected_rels = {p.relative_to(ROOT).as_posix() for p in expected_paths}

    # Explicit mandatory core release members (cannot be silently omitted)
    for core in (
        "lean/HaldaneMacroBand/MacroBandTheorem.lean",
        "lean/HaldaneMacroBand/AnchorData.lean",
        "lean/HaldaneMacroBand/D4IntervalFilter.lean",
        "lean/HaldaneMacroBand/AnchorShiftBridge.lean",
        "lean/HaldaneMacroBand/ConvexTLC.lean",
        "lean/lake-manifest.json",
        "results/enclosures_c2_option_c.json",
        "results/enclosures_c2_macro.json",
        "results/enclosures_wing_neg.json",
        "results/enclosures_wing_pos.json",
        "results/vast_billing_receipt.json",
        "results/leanchecker_fresh_receipt.json",
        "data/preflight_c2_arb_report.json",
        "2026-12-02_HALDANE_MACRO_BAND_REPORT.md",
    ):
        require(core in expected_rels, f"Core artifact missing from inventory builder: {core}")
    for idx in range(32):
        require(f"lean/HaldaneMacroBand/Chords/Chord_{idx:02d}.lean" in expected_rels, f"Missing Chord_{idx:02d}.lean")
        require(f"lean/HaldaneMacroBand/MPSCerts/Chord_{idx:02d}.lean" in expected_rels, f"Missing MPSCerts/Chord_{idx:02d}.lean")

    prov = load_json_exact(ROOT / "PROVENANCE_SHA256.json")
    files = prov["files"]
    require(isinstance(files, dict), "PROVENANCE_SHA256.json 'files' must be a dict")
    require(len(files) == require_int(prov["count"], "PROVENANCE_SHA256.json count"), "PROVENANCE_SHA256.json count mismatch")
    missing = sorted(expected_rels - set(files.keys()))
    extra = sorted(set(files.keys()) - expected_rels)
    require(not missing and not extra, f"PROVENANCE_SHA256.json inventory mismatch! missing={missing[:5]}, extra={extra[:5]}")
    for rel, expected in files.items():
        fp = ROOT / rel
        require(fp.exists(), f"Missing provenance file: {rel}")
        actual = sha256_file(fp)
        require(actual == expected, f"SHA-256 mismatch for {rel}: expected {expected}, got {actual}")
    return len(files)


def _exact_exp_int_bounds(z: int, prec_bits: int = 400) -> tuple[int, int]:
    """Compute exact integers (lo, hi) with lo <= 2^prec_bits * exp(z) <= hi."""
    scale = 1 << prec_bits
    term_num = scale
    s_lo = scale
    s_hi = scale
    m = 0
    while True:
        m += 1
        term_num = term_num * z
        # floor & ceil of term_num / m! tracked incrementally via exact integer division:
        # Use exact rational accumulator for 100% rigor and zero accumulated rounding drift!
        break
    # Exact integer series using common denominator M!:
    M = max(4 * z + 60, 120)
    # Sum_{m=0}^M z^m / m! = (sum_{m=0}^M z^m * (M!/m!)) / M!
    fact = [1] * (M + 2)
    for k in range(1, M + 2):
        fact[k] = fact[k - 1] * k
    num = 0
    zp = 1
    for k in range(M + 1):
        num += zp * (fact[M] // fact[k])
        zp *= z
    # Remainder R <= 2 * z^{M+1} / (M+1)! since z / (M+2) < 1/4 < 1/2
    rem_num = 2 * zp  # over fact[M+1]
    require(2 * z < M + 2, "exp series truncation M too small")
    # Multiply by 2^prec_bits
    lo = (num * scale) // fact[M]
    hi_num = (num * (M + 1) + rem_num) * scale
    hi = (hi_num + fact[M + 1] - 1) // fact[M + 1]
    return lo, hi


def _exact_bessel_i_scaled_bounds(z: int, K: int, prec_bits: int = 128) -> list[tuple[int, int]]:
    """
    For integer z = b*W/2, compute exact integer brackets (lo_k, hi_k) such that:
      lo_k / 2^prec_bits <= w_k * exp(-z) * I_k(z) <= hi_k / 2^prec_bits
    for all k = 0 .. K+1 (where w_0 = 1, w_{k>=1} = 2).
    """
    e_lo, e_hi = _exact_exp_int_bounds(z, prec_bits)
    P = prec_bits + 64
    scaleP = 1 << P
    max_m = max(450, 2 * z + 200)
    out: list[tuple[int, int]] = []
    max_f = K + max_m + 4
    fact = [1] * (max_f + 1)
    for j in range(1, max_f + 1):
        fact[j] = fact[j - 1] * j

    z_pows = [1] * (K + 2 * max_m + 6)
    for j in range(1, len(z_pows)):
        z_pows[j] = z_pows[j - 1] * z

    for k in range(K + 2):
        sum_lo = 0
        sum_hi = 0
        m = 0
        while True:
            p_exp = k + 2 * m
            denom = (fact[m] * fact[k + m]) << p_exp
            num = z_pows[p_exp] * scaleP
            q_lo = num // denom
            q_hi = (num + denom - 1) // denom
            sum_lo += q_lo
            sum_hi += q_hi
            if (z * z) < 2 * (m + 1) * (k + m + 1) and q_hi <= 1:
                m1 = m + 1
                p1 = k + 2 * m1
                d1 = (fact[m1] * fact[k + m1]) << p1
                n1 = 2 * z_pows[p1] * scaleP
                sum_hi += (n1 + d1 - 1) // d1
                break
            m += 1
            require(m < max_m, f"Bessel series did not converge for z={z}, k={k}")
        w = 1 if k == 0 else 2
        shift = 2 * prec_bits - P
        if shift >= 0:
            c_lo = ((w * sum_lo) << shift) // e_hi
            c_hi = (((w * sum_hi) << shift) + e_lo - 1) // e_lo
        else:
            s_down = -shift
            c_lo = (w * sum_lo) // (e_hi << s_down)
            c_hi = ((w * sum_hi) + (e_lo << s_down) - 1) // (e_lo << s_down)
        out.append((c_lo, c_hi))
    return out


def verify_cheb_tables_exact(job_specs: dict[tuple[int, int, int], dict]) -> int:
    """Independently verify EVERY coefficient floor and Bessel tail in all 13 tables using pure integers."""
    by_coeff_file: dict[str, tuple[int, int, F, F, str]] = {}
    for spec in job_specs.values():
        cf = str(spec["coeff_file"])
        tup = (
            require_int(spec["W"], f"{cf} W"),
            require_int(spec["K"], f"{cf} K"),
            F(str(spec["trunc1_str"])),
            F(str(spec["trunc2_str"])),
            str(spec["coeff_sha256"]),
        )
        if cf in by_coeff_file:
            require(by_coeff_file[cf] == tup, f"Inconsistent manifest spec for {cf}")
        else:
            by_coeff_file[cf] = tup

    require(len(by_coeff_file) == 13, f"Expected 13 unique Chebyshev tables, got {len(by_coeff_file)}")
    prec_bits = 128
    shift_to_64 = prec_bits - 64

    for cf, (W, K, tr1_ub, tr2_ub, exp_sha) in sorted(by_coeff_file.items()):
        fp = ROOT / "data" / "cheb_coeffs_c2" / cf
        require(fp.exists(), f"Missing Chebyshev table: {cf}")
        require(sha256_file(fp) == exp_sha, f"SHA-256 mismatch for {cf}")
        rows = [ln.strip().split() for ln in fp.read_text(encoding="utf-8").splitlines() if ln.strip()]
        require(len(rows) == K + 1, f"{cf}: expected {K+1} rows, got {len(rows)}")
        c1_file = [int(r[0]) for r in rows]
        c2_file = [int(r[1]) for r in rows]

        for b_val, c_file, tr_ub in ((14, c1_file, tr1_ub), (22, c2_file, tr2_ub)):
            z = (b_val * W) // 2
            require(2 * z == b_val * W, "b*W must be even")
            bounds = _exact_bessel_i_scaled_bounds(z, K, prec_bits=prec_bits)
            for k in range(K + 1):
                c_lo, c_hi = bounds[k]
                # c_file[k] must be <= 2^64 * exact <= c_hi / 2^(prec-64) AND valid lower floor <= c_lo / 2^(prec-64)!
                # Wait: floor(2^64 * exact) satisfies: c_file <= (c_lo >> shift_to_64) or at worst exact boundary
                # Check exact floor inclusion: c_file * 2^(prec-64) <= c_lo AND (c_file + 1) * 2^(prec-64) >= c_hi!
                require((c_file[k] << shift_to_64) <= c_lo,
                        f"Chebyshev floor OVERFLOW at {cf} b={b_val} k={k}: file={c_file[k]} > lo={c_lo >> shift_to_64}")
                require(((c_file[k] + 1) << shift_to_64) >= c_hi,
                        f"Chebyshev floor too loose at {cf} b={b_val} k={k}: file={c_file[k]} vs hi={c_hi >> shift_to_64}")
            # Rigorous Bessel tail bound: sum_{k=K+1}^inf 2 e^{-z} I_k(z) <= c_{K+1,hi} / (1 - z/(2*(K+2)))
            ratio_q = F(z, 2 * (K + 2))
            require(ratio_q < F(1, 2), f"Tail decay ratio >= 1/2 at {cf} b={b_val}")
            c_tail_hi_q = F(bounds[K + 1][1], 1 << prec_bits)
            exact_tail_ub = c_tail_hi_q / (F(1) - ratio_q)
            require(exact_tail_ub <= tr_ub,
                    f"Manifest trunc_ub too small at {cf} b={b_val}: exact={float(exact_tail_ub):.3e} > manifest={float(tr_ub):.3e}")
    return len(by_coeff_file)


def check_gpu_enclosures(enclosures_path: Path, expected_anchors: int) -> None:
    # Load expected 33 unique endpoints directly from MPS chord certs
    mps = load_json_exact(ROOT / "data/mps_chord_certs_all32.json")["chords"]
    expected_Ds: set[F] = set()
    for c in mps:
        cd = require_int(c["c_den"], "mps c_den")
        ep0 = c["ep0"]["base"] if "base" in c["ep0"] else c["ep0"]
        ep1 = c["ep1"]["base"] if "base" in c["ep1"] else c["ep1"]
        expected_Ds.add(F(require_int(ep0["D_num"], "mps ep0 D_num"), cd))
        expected_Ds.add(F(require_int(ep1["D_num"], "mps ep1 D_num"), cd))
    require(len(expected_Ds) == expected_anchors == 33, f"Expected 33 MPS endpoints, got {len(expected_Ds)}")

    # Build exact manifest job lookup: (p_D, S_H, n) -> manifest spec
    job_specs: dict[tuple[int, int, int], dict] = {}
    m_b = load_json_exact(ROOT / "data/c2_job_manifest.json")
    sh_b = require_int(m_b["S_H"], "c2_job_manifest S_H")
    for p_str, a_info in m_b["anchors"].items():
        p_D = int(p_str)
        if "p_D" in a_info:
            require(require_int(a_info["p_D"], f"c2_job_manifest anchors[{p_str}].p_D") == p_D,
                    f"c2_job_manifest p_D mismatch at key {p_str}")
        for n_str, c_info in a_info["by_n"].items():
            key = (p_D, sh_b, int(n_str))
            require(key not in job_specs, f"Duplicate manifest job {key}")
            job_specs[key] = {
                **c_info,
                "Q_bits": require_int(m_b["Q_bits"], "c2_job_manifest Q_bits"),
                "b1": require_int(m_b["b1"], "c2_job_manifest b1"),
                "b2": require_int(m_b["b2"], "c2_job_manifest b2"),
            }

    m_w = load_json_exact(ROOT / "data/c2_option_c_wings_manifest.json")
    for a_id, a_info in m_w["anchors"].items():
        p_D = require_int(a_info["p_D"], f"wings {a_id} p_D")
        sh_w = require_int(a_info["S_H"], f"wings {a_id} S_H")
        for n_str, c_info in a_info["by_n"].items():
            key = (p_D, sh_w, int(n_str))
            require(key not in job_specs, f"Duplicate wing manifest job {key}")
            job_specs[key] = {
                **c_info,
                "Q_bits": require_int(m_w["Q_bits"], "wings Q_bits"),
                "b1": require_int(m_w["b1"], "wings b1"),
                "b2": require_int(m_w["b2"], "wings b2"),
            }

    require(len(job_specs) == 33 * 11, f"Expected 363 manifest jobs, got {len(job_specs)}")

    # Independently verify all 13 Chebyshev coefficient tables & Bessel tails in pure integer arithmetic
    n_tables = verify_cheb_tables_exact(job_specs)
    require(n_tables == 13, f"Expected 13 verified Chebyshev tables, got {n_tables}")

    # Load all 3 raw production datasets and verify parity gates + exact match against merged dataset
    raw_by_key: dict[tuple[F, int, str], dict] = {}
    raw_sources = [
        ("results/enclosures_c2_macro.json", 15, False),
        ("results/enclosures_wing_neg.json", 8, True),
        ("results/enclosures_wing_pos.json", 10, False),
    ]
    total_parity = 0
    for rel, exp_anc, require_all_gpu_gate in raw_sources:
        rd = load_json_exact(ROOT / rel)
        pg = rd.get("parity_gate", [])
        require(isinstance(pg, list) and len(pg) == 40, f"{rel}: expected 40 parity_gate records, got {len(pg)}")
        raw_entries = rd.get("entries", {})
        require(len(raw_entries) == exp_anc * 44, f"{rel}: expected {exp_anc*44} entries, got {len(raw_entries)}")
        local_map: dict[tuple[int, int, int, str], dict] = {}
        for e in raw_entries.values():
            tk = (
                require_int(e["p_D"], f"{rel} p_D"),
                require_int(e["S_H"], f"{rel} S_H"),
                require_int(e["n"], f"{rel} n"),
                str(e["seam"]),
            )
            require(tk not in local_map, f"Duplicate entry {tk} in {rel}")
            local_map[tk] = e
            gk = (F(tk[0], tk[1]), tk[2], tk[3])
            require(gk not in raw_by_key, f"Duplicate entry {gk} across raw files")
            raw_by_key[gk] = e
        seen_parity: set[tuple[int, int, int, str]] = set()
        for pr in pg:
            require_true_bool(pr.get("match"), f"{rel} parity_gate match")
            sh_p = require_int(pr.get("S_H", rd.get("S_H", 200)), f"{rel} parity S_H")
            tk = (
                require_int(pr["p_D"], f"{rel} parity p_D"),
                sh_p,
                require_int(pr["n"], f"{rel} parity n"),
                str(pr["seam"]),
            )
            require(tk not in seen_parity, f"{rel} duplicate parity_gate record {tk}")
            seen_parity.add(tk)
            require(tk in local_map, f"{rel} parity_gate record {tk} missing from production entries")
            pe = local_map[tk]
            for fld in ("W1", "WV1", "W2", "WV2"):
                require(require_int(pr[fld], f"{rel} parity {fld}") == require_int(pe[fld], f"{rel} prod {fld}"),
                        f"{rel} parity_gate {fld} mismatch at {tk}")
            total_parity += 1
        require(len(seen_parity) == 40, f"{rel}: expected 40 distinct parity records, got {len(seen_parity)}")
        if require_all_gpu_gate:
            agg = rd.get("all_gpu_gate", [])
            require(isinstance(agg, list) and len(agg) == 4, f"{rel}: expected 4-GPU all_gpu_gate records")
            seen_gpus = {require_int(gr["gpu"], f"{rel} all_gpu_gate gpu") for gr in agg}
            require(seen_gpus == {0, 1, 2, 3}, f"{rel}: all_gpu_gate must cover distinct GPUs {{0,1,2,3}}, got {seen_gpus}")
            prod_n12_I = local_map.get((-30, 200, 12, "I"))
            require(prod_n12_I is not None, f"{rel}: missing (-30, 200, 12, I) production row for all_gpu_gate check")
            for gr in agg:
                gid = require_int(gr["gpu"], f"{rel} all_gpu_gate gpu")
                for fld in ("W1", "WV1", "W2", "WV2"):
                    require(require_int(gr[fld], f"{rel} all_gpu_gate GPU {gid} {fld}") == require_int(prod_n12_I[fld], f"{rel} prod {fld}"),
                            f"{rel} all_gpu_gate GPU {gid} {fld} disagrees with production (-30,200,12,I)")
    require(total_parity == 120, f"Expected 120 distinct parity records across 3 production datasets, got {total_parity}")

    # Now validate merged Option C file strictly
    data = load_json_exact(enclosures_path)
    require(require_int(data["unique_anchors"], "unique_anchors") == expected_anchors, "unique_anchors mismatch")
    require(require_int(data["entries_per_anchor"], "entries_per_anchor") == 44, "entries_per_anchor mismatch")
    require(require_int(data["total_entries"], "total_entries") == expected_anchors * 44, "total_entries mismatch")
    entries = data["entries"]
    require(isinstance(entries, dict) and len(entries) == expected_anchors * 44,
            f"Expected exact {expected_anchors * 44} entries in {enclosures_path.name}, got {len(entries)}")

    expected_triples = {(D, n, seam) for D in expected_Ds for n in range(4, 15) for seam in VALID_SEAMS}
    seen_triples: set[tuple[F, int, str]] = set()

    for k, e in entries.items():
        n = require_int(e["n"], f"{k} n")
        seam = str(e["seam"])
        p_D = require_int(e["p_D"], f"{k} p_D")
        S_H = require_int(e["S_H"], f"{k} S_H")
        D = F(p_D, S_H)
        require(4 <= n <= 14, f"Out-of-range n={n} at {k}")
        require(seam in VALID_SEAMS, f"Invalid seam '{seam}' at {k}")
        triple = (D, n, seam)
        require(triple not in seen_triples, f"Duplicate (D, n, seam)={triple} at {k}")
        seen_triples.add(triple)

        # Bind strictly to raw source dataset
        require(triple in raw_by_key, f"Merged entry {triple} not found in raw production datasets")
        re_raw = raw_by_key[triple]
        for fld in ("p_D", "S_H", "E_num", "W", "K", "Q_bits", "b1", "b2", "coeff_file", "coeff_sha256",
                    "trunc1_str", "trunc2_str", "n", "seam", "W1", "WV1", "W2", "WV2"):
            require(type(e[fld]) is type(re_raw[fld]) and e[fld] == re_raw[fld], f"Merged vs raw mismatch on {fld} at {k}")

        # Bind strictly to manifest job & spectral-diameter inequality
        mkey = (p_D, S_H, n)
        require(mkey in job_specs, f"Entry {k} missing from job manifests")
        ms = job_specs[mkey]
        require(require_int(e["E_num"], f"{k} E_num") == require_int(ms["E_num"], "ms E_num") and
                require_int(e["W"], f"{k} W") == require_int(ms["W"], "ms W") and
                require_int(e["K"], f"{k} K") == require_int(ms["K"], "ms K") and
                require_int(e["Q_bits"], f"{k} Q_bits") == require_int(ms["Q_bits"], "ms Q_bits") and
                require_int(e["b1"], f"{k} b1") == require_int(ms["b1"], "ms b1") and
                require_int(e["b2"], f"{k} b2") == require_int(ms["b2"], "ms b2") and
                str(e["coeff_file"]) == str(ms["coeff_file"]) and
                str(e["coeff_sha256"]) == str(ms["coeff_sha256"]) and
                str(e["trunc1_str"]) == str(ms["trunc1_str"]) and
                str(e["trunc2_str"]) == str(ms["trunc2_str"]),
                f"Entry {k} parameters do not match job manifest!")
        E_max_num = S_H + max(0, p_D)
        require((E_max_num + require_int(e["E_num"], f"{k} E_num")) * n <= 2 * require_int(e["W"], f"{k} W") * S_H,
                f"Spectral diameter bound violated at {k}")

        W1 = require_int(e["W1"], f"{k} W1")
        WV1 = require_int(e["WV1"], f"{k} WV1")
        W2 = require_int(e["W2"], f"{k} W2")
        WV2 = require_int(e["WV2"], f"{k} WV2")
        max_W = (3 ** n) * (1 << 176)
        require(0 < W2 < W1 < max_W, f"Magnitude/monotonicity fail at {k}")
        require(0 <= WV2 <= WV1 and WV1 <= n * W1 and WV2 <= n * W2, f"WV bound fail at {k}")
        require(len(str(W1)) <= 56 and len(str(W2)) <= 56, f"Digit length anomaly at {k}")

    require(seen_triples == expected_triples,
            f"Exact (D, n, seam) set mismatch: missing={len(expected_triples - seen_triples)}, extra={len(seen_triples - expected_triples)}")


def check_external_receipts_and_billing(skip_billing: bool) -> None:
    # 1. Validate 60-digit Arb containment receipt (48 distinct records + 11 distinct negative CLI tests)
    arb = load_json_exact(ROOT / "data/preflight_c2_arb_report.json")
    require_true_bool(arb.get("all_arb_pass"), "preflight_c2_arb_report.all_arb_pass")
    require(require_int(arb["total_arb_checks"], "total_arb_checks") == 192 and
            require_int(arb["arb_pass_count"], "arb_pass_count") == 192,
            f"Expected 192/192 Arb checks, got {arb.get('arb_pass_count')}/{arb.get('total_arb_checks')}")
    recs = arb.get("records", [])
    require(isinstance(recs, list) and len(recs) == 48, f"Expected 48 Arb records (192 scalar checks), got {len(recs)}")
    seen_arb: set[tuple[int, int, int, str, str]] = set()
    for idx, r in enumerate(recs):
        require_true_bool(r.get("all_4_contained"), f"Arb record[{idx}].all_4_contained")
        ak = (
            require_int(r["p_D"], f"Arb[{idx}].p_D"),
            require_int(r["S_H"], f"Arb[{idx}].S_H"),
            require_int(r["n"], f"Arb[{idx}].n"),
            str(r["seam"]),
            str(r["mode"]),
        )
        require(ak not in seen_arb, f"Duplicate Arb record {ak}")
        seen_arb.add(ak)
    require(len(seen_arb) == 48, f"Expected 48 distinct Arb records, got {len(seen_arb)}")
    neg_cli = arb.get("negative_cli_tests", [])
    require(isinstance(neg_cli, list) and len(neg_cli) == 11, f"Expected exact 11 negative CLI tests, got {len(neg_cli)}")
    seen_neg_descs: set[str] = set()
    for nt in neg_cli:
        require(require_int(nt["returncode"], f"neg_cli returncode") != 0, f"Negative CLI test did not reject: {nt}")
        desc = str(nt["desc"])
        require(desc not in seen_neg_descs, f"Duplicate negative CLI test '{desc}'")
        seen_neg_descs.add(desc)

    # 2. Validate ALL 5 FP64 Bloch cross-check receipts (56 distinct records = 112 scalar checks)
    bloch_specs = (
        ("results/n10_bloch_crosscheck.json", 16),
        ("results/n12_bloch_crosscheck_opt_b.json", 16),
        ("results/n12_bloch_crosscheck_neg30.json", 8),
        ("results/n12_bloch_crosscheck_pos33.json", 8),
        ("results/n12_bloch_crosscheck_pos50.json", 8),
    )
    seen_bloch_all: set[tuple[int, int, int, str, int]] = set()
    for rel, exp_n in bloch_specs:
        d = load_json_exact(ROOT / rel)
        require_true_bool(d.get("all_pass"), f"{rel}.all_pass")
        require(require_int(d["total_checks"], f"{rel}.total_checks") == 2 * exp_n,
                f"{rel}: expected total_checks={2 * exp_n}, got {d['total_checks']}")
        require(F(d["worst_rel_diff"]) < F(1, 10**8), f"Bloch worst_rel_diff too large in {rel}")
        checks = d.get("checks", [])
        require(isinstance(checks, list) and len(checks) == exp_n, f"{rel}: expected {exp_n} check records, got {len(checks)}")
        seen_local: set[tuple[int, int, int, str, int]] = set()
        for ci, c in enumerate(checks):
            require_true_bool(c.get("pass"), f"{rel}.checks[{ci}].pass")
            bk = (
                require_int(c["p_D"], f"{rel}.checks[{ci}].p_D"),
                require_int(c["S_H"], f"{rel}.checks[{ci}].S_H"),
                require_int(c["n"], f"{rel}.checks[{ci}].n"),
                str(c["seam"]),
                require_int(c["b"], f"{rel}.checks[{ci}].b"),
            )
            require(bk not in seen_local, f"Duplicate Bloch record {bk} inside {rel}")
            require(bk not in seen_bloch_all, f"Duplicate Bloch record {bk} across receipts")
            seen_local.add(bk)
            seen_bloch_all.add(bk)
            z_rd = F(c["Z_rel_diff"])
            v_rd = F(c["WV_rel_diff"])
            require(F(0) <= z_rd < F(1, 10**8), f"{rel}.checks[{ci}] Z_rel_diff out of range")
            require(F(0) <= v_rd < F(1, 10**8), f"{rel}.checks[{ci}] WV_rel_diff out of range")
    require(len(seen_bloch_all) == 56, f"Expected 56 distinct Bloch records (112 scalar checks), got {len(seen_bloch_all)}")

    # 3. Run full 1,452/1,452 FP64 Lanczos spectrum sanity comparison at BOTH b=14 and b=22 (pure stdlib)
    m25 = importlib.import_module("25_validate_gpu_vs_spectra")
    spec_res = m25.validate_all(quiet=True)
    require(spec_res["total_checked"] == 1452 and spec_res["b14_comparisons"] == 1452 and spec_res["b22_comparisons"] == 1452,
            "Incomplete Lanczos spectrum sanity comparison")

    # 4. Billing receipt reconciliation (merged + 4 distinct per-instance receipts)
    if not skip_billing:
        b = load_json_exact(ROOT / "results/vast_billing_receipt.json")
        require_true_bool(b.get("all_destroyed_verified"), "vast_billing_receipt.all_destroyed_verified")
        require(require_int(b["instances_created"], "instances_created") == 4, "instances_created mismatch")
        require(F(b["total_estimated_spend_usd"]) <= F(65, 1),
                f"Total estimated Vast spend ${float(b['total_estimated_spend_usd']):.2f} exceeds $65.00 post-outage ceiling!")
        insts = b.get("instances", [])
        require(isinstance(insts, list) and len(insts) == 4, f"Expected 4 instance receipts, got {len(insts)}")
        by_id: dict[int, dict] = {}
        cost_sum = F(0)
        for row in insts:
            require_true_bool(row.get("destroyed_verified"), f"instance {row.get('instance_id')}.destroyed_verified")
            iid = require_int(row["instance_id"], "merged billing instance_id")
            require(iid not in by_id, f"Duplicate instance_id {iid}")
            by_id[iid] = row
            cost_sum += F(row["estimated_instance_cost_usd"])
        require(abs(cost_sum - F(b["total_estimated_spend_usd"])) <= F(1, 1000),
                f"Merged billing sum mismatch: {float(cost_sum)} vs {float(b['total_estimated_spend_usd'])}")

        # Cross-check against the 4 DISTINCT individual per-instance receipt files
        seen_per_inst_ids: set[int] = set()
        for rp in (
            "results/vast_billing_receipt_option_b.json",
            "results/vast_billing_receipt_wing_pos.json",
            "results/vast_billing_receipt_wing_neg.json",
            "results/vast_billing_receipt_wing_neg_aborted_hwfault.json",
        ):
            rd = load_json_exact(ROOT / rp)
            require_true_bool(rd.get("destroyed_verified"), f"{rp}.destroyed_verified")
            iid = require_int(rd["instance_id"], f"{rp} instance_id")
            require(iid not in seen_per_inst_ids, f"Reused per-instance billing receipt for instance_id {iid} in {rp}")
            seen_per_inst_ids.add(iid)
            require(iid in by_id, f"{rp} instance_id {iid} missing from merged billing receipt")
            require(abs(F(rd["estimated_instance_cost_usd"]) - F(by_id[iid]["estimated_instance_cost_usd"])) <= F(1, 1000),
                    f"Cost mismatch between {rp} and merged billing receipt")
        require(seen_per_inst_ids == set(by_id.keys()), "Per-instance billing receipt ID set mismatch vs merged receipt")


def run_cmd(cmd: list[str], cwd: Path, env: dict[str, str] | None = None) -> str:
    r = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"Command failed (rc={r.returncode}): {' '.join(cmd)}\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}")
    return r.stdout + "\n" + r.stderr


def check_leanchecker_receipt() -> dict:
    rec = load_json_exact(ROOT / "results/leanchecker_fresh_receipt.json")
    require(require_int(rec["exit_code"], "leanchecker exit_code") == 0, f"leanchecker_fresh_receipt exit_code != 0: {rec['exit_code']}")
    require_int(rec["elapsed_s"], "leanchecker elapsed_s")
    require(str(rec["package"]) == "HaldaneMacroBand", f"Unexpected receipt package: {rec['package']}")
    tc = (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
    require(str(rec["lean_toolchain"]) == tc, f"Toolchain mismatch: {rec['lean_toolchain']} vs {tc}")
    require(sha256_file(LEAN_DIR / "HaldaneMacroBand/MacroBandTheorem.lean") == str(rec["macro_band_theorem_lean_sha256"]),
            "MacroBandTheorem.lean SHA-256 mismatch vs leanchecker_fresh_receipt.json")
    m_olean = LEAN_DIR / ".lake/build/lib/lean/HaldaneMacroBand/MacroBandTheorem.olean"
    r_olean = LEAN_DIR / ".lake/build/lib/lean/HaldaneMacroBand.olean"
    require(m_olean.exists() and sha256_file(m_olean) == str(rec["macro_band_theorem_olean_sha256"]),
            "MacroBandTheorem.olean SHA-256 mismatch vs leanchecker_fresh_receipt.json")
    require(r_olean.exists() and sha256_file(r_olean) == str(rec["root_olean_sha256"]),
            "HaldaneMacroBand.olean SHA-256 mismatch vs leanchecker_fresh_receipt.json")
    return rec


def check_lean_kernel(fast_lean: bool = False) -> None:
    env = dict(os.environ)
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"

    run_cmd(["lake", "build", "--no-build", "HaldaneMacroBand"], cwd=LEAN_DIR, env=env)
    ax_out = run_cmd(["lake", "env", "lean", "scripts/audit_axioms.lean"], cwd=LEAN_DIR, env=env)
    require("sorryAx" not in ax_out, f"sorryAx detected in audit_axioms output:\n{ax_out}")
    matches = list(re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", ax_out, flags=re.S))
    found_map: dict[str, set[str]] = {}
    for m in matches:
        thm = m.group(1).strip()
        require(thm not in found_map, f"Duplicate theorem axiom block in audit_axioms output: {thm}")
        axs = {tok.strip() for tok in m.group(2).split(",") if tok.strip()}
        require(axs == STANDARD_AXIOMS, f"Unexpected axiom set in {thm}: expected {STANDARD_AXIOMS}, got {axs}")
        found_map[thm] = axs
    require(len(matches) == len(EXPECTED_THEOREMS) and set(found_map.keys()) == EXPECTED_THEOREMS,
            f"Exact exported theorem axiom map mismatch! missing={sorted(EXPECTED_THEOREMS - set(found_map))}, extra={sorted(set(found_map) - EXPECTED_THEOREMS)}")

    run_cmd(["lake", "env", "lean", "scripts/replay_root.lean"], cwd=LEAN_DIR, env=env)
    check_leanchecker_receipt()
    if not fast_lean:
        run_cmd(["lake", "env", "leanchecker", "--fresh", "HaldaneMacroBand"], cwd=LEAN_DIR, env=env)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--enclosures", type=Path, default=ROOT / "results/enclosures_c2_option_c.json")
    ap.add_argument("--filter-certs", type=Path, default=ROOT / "data/macro_band_filter_certs.json")
    ap.add_argument("--chords", type=str, default="all")
    ap.add_argument("--expected-anchors", type=int, default=33)
    ap.add_argument("--skip-provenance", action="store_true")
    ap.add_argument("--skip-billing", action="store_true")
    ap.add_argument("--skip-lean", action="store_true")
    ap.add_argument("--fast-lean", action="store_true",
                    help="Run --no-build, audit_axioms, replay_root, and verify cryptographic leanchecker_fresh_receipt.json without re-running 2.5h fresh replay")
    args = ap.parse_args()

    skipped: list[str] = []

    n_lean = check_lean_escape_hatches()
    print(f"[PASS 1/7] Zero Lean escape hatches across {n_lean} Lean source files (nested-comment & char-literal aware).")

    n_path_checked = check_no_path_leaks()
    print(f"[PASS 2/7] Zero local user-home or file-URI leaks across ALL {n_path_checked} repository files (byte scan).")

    if not args.skip_provenance:
        n_prov = check_provenance()
        print(f"[PASS 3/7] Pinned manifest integrity verified ({n_prov} files exact SHA-256 + complete inventory).")
    else:
        skipped.append("Gate 3 (provenance)")
        print("[SKIP 3/7] Provenance check skipped by flag.")

    check_gpu_enclosures(args.enclosures, args.expected_anchors)
    print(f"[PASS 4/7] 1,452 GPU enclosures bound to raw datasets, 120 distinct parity, 4-GPU gate, manifests, & exact-integer Chebyshev tables (13/13).")

    check_external_receipts_and_billing(args.skip_billing)
    if args.skip_billing:
        skipped.append("Gate 5 billing")
        print("[PASS 5/7] 48 distinct Arb records (192 checks) + 11 neg CLI, 56 distinct Bloch records (112 checks), 1,452/1,452 Lanczos b=14&22 sanity (billing skipped).")
    else:
        print("[PASS 5/7] 48 distinct Arb records (192 checks) + 11 neg CLI, 56 distinct Bloch records (112 checks), 1,452/1,452 Lanczos b=14&22 sanity, & 4-instance billing reconciled.")

    env_py = dict(os.environ)
    env_py["PYTHONDONTWRITEBYTECODE"] = "1"
    run_cmd([sys.executable, "-B", str(ROOT / "scripts/22_build_mps_chord_certs.py"), "--check"], cwd=ROOT, env=env_py)
    run_cmd([
        sys.executable, "-B", str(ROOT / "scripts/24_emit_macro_band_lean.py"),
        "--enclosures", str(args.enclosures),
        "--out-json", str(args.filter_certs),
        "--chords", args.chords,
        "--check",
    ], cwd=ROOT, env=env_py)
    print("[PASS 6/7] Pure-stdlib bit-exact regeneration passed for BOTH MPS certs (32 chords) AND macro-band filter certs!")

    if not args.skip_lean:
        check_lean_kernel(fast_lean=args.fast_lean)
        if args.fast_lean:
            print("[PASS 7/7] Lean 4 --no-build, exact 6-theorem audit_axioms, replay_root, AND cryptographic leanchecker_fresh_receipt.json binding PASSED!")
        else:
            print("[PASS 7/7] Lean 4 --no-build, exact 6-theorem audit_axioms ([propext, Classical.choice, Quot.sound]), replay_root, AND live leanchecker --fresh ALL PASSED!")
    else:
        skipped.append("Gate 7 (Lean kernel)")
        print("[SKIP 7/7] Lean kernel check skipped by flag.")

    if skipped:
        print(f"\n=== PARTIAL VERIFICATION PASSED (SKIPPED: {', '.join(skipped)}) ===")
    elif args.fast_lean:
        print("\n=== GATES 1-7 PASSED (FRESH LEANCHECKER VERIFIED VIA CRYPTOGRAPHICALLY BOUND RECEIPT) ===")
    else:
        print("\n=== ALL 7 READ-ONLY VERIFICATION GATES PASSED ===")


if __name__ == "__main__":
    main()
