#!/usr/bin/env python3
"""
Standalone Bit-Exact High-n (n = 11, 12) CPU==GPU Parity Verification for Option C Enclosures.

Compiles scripts/chebyshev_enclose_c2_cpu.cpp into a temporary directory (auto-removed on exit)
and replays 30 high-n production GPU entries directly on local CPU:
  - All 15/15 anchors of option_b_core (results/enclosures_c2_macro.json) at n = 11,
    covering all four D_4 seams {I, Rz, R4, Rx} (>= 3 anchors per seam).
  - All 10/10 anchors of option_c_wing_pos (results/enclosures_wing_pos.json) at n = 11,
    covering all four D_4 seams {I, Rz, R4, Rx} (>= 2 anchors per seam).
  - 5 spot checks at n = 12 spanning all three production rigs, D = 0, and both band
    endpoints (D = -3/20 and D = +1/4).

For every entry, asserts bit-exact 256-bit integer equality of (W1, WV1, W2, WV2) covering
both inverse temperatures b in {14, 22} and both unweighted Z and diagonal-weighted V traces
against BOTH the merged dataset (results/enclosures_c2_option_c.json) and the corresponding
raw per-rig dataset.

Usage:
  python3 -B packaging/verify_high_n_cpu_gpu_parity.py [--threads 16]
  python3 -B packaging/verify_high_n_cpu_gpu_parity.py --check

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import fcntl
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
CPU_SRC = ROOT / "scripts" / "chebyshev_enclose_c2_cpu.cpp"
COEFF_DIR = ROOT / "data" / "cheb_coeffs_c2"
MERGED_PATH = ROOT / "results" / "enclosures_c2_option_c.json"
RAW_PATHS = {
    "option_b_core": ROOT / "results" / "enclosures_c2_macro.json",
    "option_c_wing_pos": ROOT / "results" / "enclosures_wing_pos.json",
    "option_c_wing_neg": ROOT / "results" / "enclosures_wing_neg.json",
}
RECEIPT_PATH = ROOT / "packaging" / "high_n_cpu_gpu_parity_receipt.json"

SEAM_TO_ID = {"I": 0, "Rz": 1, "R4": 2, "Rx": 3}

# Deterministic schedule covering:
#   - 15/15 option_b_core anchors at n = 11 (5 I, 4 Rz, 3 R4, 3 Rx)
#   - 10/10 option_c_wing_pos anchors at n = 11 (3 I, 3 Rz, 2 R4, 2 Rx)
#   - 5 spot checks at n = 12 across all 3 rigs + D = 0 + both endpoints
SCHEDULE: list[tuple[str, str, int, str]] = [
    # option_b_core (15/15 anchors at n = 11)
    ("option_b_core", "-20_200", 11, "I"),
    ("option_b_core", "-18_200", 11, "Rz"),
    ("option_b_core", "-16_200", 11, "R4"),
    ("option_b_core", "-13_200", 11, "Rx"),
    ("option_b_core", "-10_200", 11, "I"),
    ("option_b_core", "-5_200", 11, "Rz"),
    ("option_b_core", "0_200", 11, "I"),
    ("option_b_core", "5_200", 11, "R4"),
    ("option_b_core", "10_200", 11, "Rx"),
    ("option_b_core", "15_200", 11, "I"),
    ("option_b_core", "20_200", 11, "Rz"),
    ("option_b_core", "23_200", 11, "R4"),
    ("option_b_core", "25_200", 11, "Rx"),
    ("option_b_core", "28_200", 11, "Rz"),
    ("option_b_core", "30_200", 11, "I"),
    # option_c_wing_pos (10/10 anchors at n = 11)
    ("option_c_wing_pos", "33_200", 11, "I"),
    ("option_c_wing_pos", "36_200", 11, "Rz"),
    ("option_c_wing_pos", "39_200", 11, "R4"),
    ("option_c_wing_pos", "42_200", 11, "Rx"),
    ("option_c_wing_pos", "44_200", 11, "I"),
    ("option_c_wing_pos", "46_200", 11, "Rz"),
    ("option_c_wing_pos", "47_200", 11, "R4"),
    ("option_c_wing_pos", "48_200", 11, "Rx"),
    ("option_c_wing_pos", "49_200", 11, "I"),
    ("option_c_wing_pos", "50_200", 11, "Rz"),
    # n = 12 spot checks across all 3 rigs (including D = -0.150, -0.100, 0, +0.165, +0.250)
    ("option_b_core", "-20_200", 12, "I"),
    ("option_b_core", "0_200", 12, "Rz"),
    ("option_c_wing_pos", "33_200", 12, "I"),
    ("option_c_wing_pos", "50_200", 12, "Rz"),
    ("option_c_wing_neg", "-30_200", 12, "I"),
]


def fail(msg: str) -> None:
    raise RuntimeError(msg)


def require(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def require_int(val: Any, label: str) -> int:
    if type(val) is not int:
        fail(f"{label} must be an exact int, got {type(val).__name__}: {val!r}")
    return val


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            fail(f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def load_json_strict(path: Path) -> Any:
    return json.loads(
        path.read_text(encoding="utf-8"),
        parse_float=Fraction,
        object_pairs_hook=_no_dup_pairs,
    )


def find_raw_entry(raw_entries: dict[str, Any], p_D: int, S_H: int, n: int, seam: str) -> dict[str, Any]:
    matches = [
        v
        for v in raw_entries.values()
        if require_int(v["p_D"], "raw.p_D") == p_D
        and require_int(v["S_H"], "raw.S_H") == S_H
        and require_int(v["n"], "raw.n") == n
        and v["seam"] == seam
    ]
    require(len(matches) == 1, f"Expected 1 raw entry for ({p_D}/{S_H}, n={n}, {seam}), found {len(matches)}")
    return matches[0]


def parse_cpu_result(stdout: str) -> dict[str, int | float]:
    lines = [ln.strip() for ln in stdout.splitlines() if ln.strip().startswith("RESULT ")]
    require(len(lines) == 1, f"Expected 1 RESULT line from CPU engine, got {len(lines)}: {stdout!r}")
    parsed: dict[str, int | float] = {}
    for tok in lines[0].split()[1:]:
        require("=" in tok, f"Malformed RESULT token: {tok!r}")
        k, v = tok.split("=", 1)
        if k == "elapsed_s":
            parsed[k] = float(v)
        else:
            parsed[k] = int(v)
    return parsed


def load_datasets() -> tuple[dict[str, Any], dict[str, dict[str, Any]]]:
    merged = load_json_strict(MERGED_PATH)
    merged_entries = merged["entries"]
    require(isinstance(merged_entries, dict) and len(merged_entries) == 1452, "Invalid merged enclosures JSON")
    raw_by_source: dict[str, dict[str, Any]] = {}
    for label, path in RAW_PATHS.items():
        d = load_json_strict(path)
        ents = d["entries"] if isinstance(d, dict) and "entries" in d else d
        require(isinstance(ents, dict) and len(ents) > 0, f"Invalid raw enclosures JSON: {path.name}")
        raw_by_source[label] = ents
    return merged_entries, raw_by_source


def require_pos_num(v: Any, label: str) -> float:
    require(
        isinstance(v, (int, float, Fraction)) and not isinstance(v, bool) and math.isfinite(float(v)) and float(v) > 0.0,
        f"Expected finite positive number for {label}, got {v!r}",
    )
    return float(v)


def _canonical_lock_path(repo_root: Path) -> Path:
    lock_dir = Path(os.path.realpath("/tmp"))
    root_hash = hashlib.sha256(str(repo_root.resolve()).encode("utf-8")).hexdigest()[:16]
    return lock_dir / f"rs9_c2_macro_stamp_{root_hash}.lock"


def _require_no_symlink_in_relpath(repo_root: Path, rel: Path) -> None:
    cur = repo_root
    for part in rel.parts:
        cur = cur / part
        require(not cur.is_symlink(), f"Refusing symlink component in {rel}: {cur}")


def verify_receipt_readonly(quiet: bool = False) -> dict[str, Any]:
    require(RECEIPT_PATH.exists(), f"Missing receipt: {RECEIPT_PATH.relative_to(ROOT)}")
    rec = load_json_strict(RECEIPT_PATH)
    require(rec.get("schema") == "rs9-haldane-c2-high-n-cpu-gpu-parity-v1", "Unexpected receipt schema")
    require(rec.get("all_bit_exact") is True, "Receipt all_bit_exact is not true")
    require(rec.get("engine_source") == "scripts/chebyshev_enclose_c2_cpu.cpp", "Unexpected receipt engine_source")
    require(require_int(rec.get("threads"), "threads") >= 1, "Invalid receipt threads")
    total_elapsed_s = require_pos_num(rec.get("total_elapsed_s"), "total_elapsed_s")

    # Verify cryptographic bindings to frozen workspace files
    hashes = rec["input_sha256"]
    expected_files = {
        "scripts/chebyshev_enclose_c2_cpu.cpp": CPU_SRC,
        "results/enclosures_c2_option_c.json": MERGED_PATH,
        "results/enclosures_c2_macro.json": RAW_PATHS["option_b_core"],
        "results/enclosures_wing_pos.json": RAW_PATHS["option_c_wing_pos"],
        "results/enclosures_wing_neg.json": RAW_PATHS["option_c_wing_neg"],
    }
    require(set(hashes.keys()) == set(expected_files.keys()), "Receipt input_sha256 key mismatch")
    for rel, fp in expected_files.items():
        actual = sha256_file(fp)
        require(hashes[rel] == actual, f"SHA-256 mismatch for {rel}: receipt={hashes[rel]}, disk={actual}")

    merged_entries, raw_by_source = load_datasets()
    cases = rec["cases"]
    require(isinstance(cases, list) and len(cases) == len(SCHEDULE), f"Expected {len(SCHEDULE)} cases in receipt")

    seen_keys: set[str] = set()
    n11_by_rig: dict[str, set[str]] = {"option_b_core": set(), "option_c_wing_pos": set()}
    seams_by_rig_n11: dict[str, set[str]] = {"option_b_core": set(), "option_c_wing_pos": set()}
    seam_counts_n11: dict[str, dict[str, int]] = {
        "option_b_core": {s: 0 for s in SEAM_TO_ID},
        "option_c_wing_pos": {s: 0 for s in SEAM_TO_ID},
    }
    n12_rigs: set[str] = set()
    n12_keys: list[str] = []
    coeff_sha_cache: dict[str, str] = {}
    case_elapsed_sum = 0.0

    for idx, (case, sched) in enumerate(zip(cases, SCHEDULE), 1):
        exp_src, exp_anchor, exp_n, exp_seam = sched
        exp_key = f"{exp_anchor}_{exp_n}_{exp_seam}"
        key = case["key"]
        require(key == exp_key, f"Schedule order/key mismatch at index {idx}: got {key!r}, expected {exp_key!r}")
        require(key not in seen_keys, f"Duplicate case in receipt: {key}")
        seen_keys.add(key)
        src = case["source_label"]
        require(src == exp_src and src in raw_by_source, f"Unexpected source_label on {key}: {src!r}")
        require(case.get("anchor_id") == exp_anchor, f"Unexpected anchor_id on {key}: {case.get('anchor_id')!r}")
        require(
            case.get("source_file") == RAW_PATHS[src].relative_to(ROOT).as_posix(),
            f"Unexpected source_file on {key}: {case.get('source_file')!r}",
        )
        require(case["all_4_bit_exact"] is True, f"Case {key} did not pass bit-exact check")
        require(case["matches_merged"] is True and case["matches_raw"] is True, f"Case {key} missing binding flags")
        require(require_int(case.get("b1"), f"{key}.b1") == 14, f"Unexpected b1 on {key}")
        require(require_int(case.get("b2"), f"{key}.b2") == 22, f"Unexpected b2 on {key}")
        case_elapsed_sum += require_pos_num(case.get("cpu_elapsed_s"), f"{key}.cpu_elapsed_s")

        m_ent = merged_entries[key]
        p_D = require_int(case["p_D"], f"{key}.p_D")
        S_H = require_int(case["S_H"], f"{key}.S_H")
        n = require_int(case["n"], f"{key}.n")
        seam = case["seam"]
        require(n == exp_n and seam == exp_seam, f"Unexpected (n, seam) on {key}: ({n}, {seam})")
        D_frac = Fraction(p_D, S_H)
        exp_D_str = f"{D_frac.numerator}/{D_frac.denominator}"
        require(
            case.get("D_rational") == exp_D_str,
            f"Bad D_rational on {key}: got {case.get('D_rational')!r}, expected {exp_D_str!r}",
        )

        # Verify coefficient filename & SHA-256 against merged entry AND on-disk frozen table
        coeff_file = case.get("coeff_file")
        coeff_sha = case.get("coeff_sha256")
        require(isinstance(coeff_file, str) and coeff_file == m_ent["coeff_file"], f"Bad coeff_file on {key}")
        if coeff_file not in coeff_sha_cache:
            coeff_path = COEFF_DIR / coeff_file
            require(coeff_path.is_file(), f"Missing coefficient file on disk: {coeff_file}")
            coeff_sha_cache[coeff_file] = sha256_file(coeff_path)
        actual_csha = coeff_sha_cache[coeff_file]
        require(
            coeff_sha == m_ent["coeff_sha256"] == actual_csha,
            f"coeff_sha256 mismatch on {key}: receipt={coeff_sha}, disk={actual_csha}",
        )

        r_ent = find_raw_entry(raw_by_source[src], p_D, S_H, n, seam)

        require(require_int(case["total_mult"], f"{key}.total_mult") == 3**n, f"Bad total_mult for {key}")
        for fld in ("p_D", "S_H", "n", "E_num", "W", "K", "Q_bits", "W1", "WV1", "W2", "WV2"):
            cv = require_int(case[fld], f"{key}.{fld}")
            mv = require_int(m_ent[fld], f"merged.{key}.{fld}")
            rv = require_int(r_ent[fld], f"raw.{key}.{fld}")
            require(cv == mv == rv, f"Bit-exact mismatch on {key}.{fld}")

        if n == 11 and src in n11_by_rig:
            n11_by_rig[src].add(case["anchor_id"])
            seams_by_rig_n11[src].add(seam)
            seam_counts_n11[src][seam] += 1
        elif n == 12:
            n12_rigs.add(src)
            n12_keys.append(key)

    require(len(n11_by_rig["option_b_core"]) == 15, "Missing option_b_core anchors at n=11")
    require(len(n11_by_rig["option_c_wing_pos"]) == 10, "Missing option_c_wing_pos anchors at n=11")
    require(seams_by_rig_n11["option_b_core"] == set(SEAM_TO_ID.keys()), "option_b_core n=11 missing seams")
    require(seams_by_rig_n11["option_c_wing_pos"] == set(SEAM_TO_ID.keys()), "option_c_wing_pos n=11 missing seams")
    require({"option_b_core", "option_c_wing_pos", "option_c_wing_neg"}.issubset(n12_rigs), "Missing n=12 rig coverage")

    require(
        total_elapsed_s >= case_elapsed_sum * 0.99,
        f"Inconsistent total_elapsed_s={total_elapsed_s} < sum(cpu_elapsed_s)={case_elapsed_sum:.3f}",
    )

    # Verify every publication summary field (strict int types, no bools/floats) matches the verified case records
    summary = rec.get("summary")
    require(isinstance(summary, dict), "Missing receipt summary object")
    require(require_int(summary.get("total_cases"), "summary.total_cases") == len(cases), "Bad summary.total_cases")
    require(
        require_int(summary.get("n11_cases"), "summary.n11_cases") == sum(1 for c in cases if c["n"] == 11),
        "Bad summary.n11_cases",
    )
    require(
        require_int(summary.get("n12_cases"), "summary.n12_cases") == len(n12_keys),
        "Bad summary.n12_cases",
    )
    require(
        require_int(summary.get("option_b_core_n11_anchors_covered"), "summary.core_n11") == 15,
        "Bad summary.option_b_core_n11_anchors_covered",
    )
    require(
        require_int(summary.get("option_c_wing_pos_n11_anchors_covered"), "summary.pos_n11") == 10,
        "Bad summary.option_c_wing_pos_n11_anchors_covered",
    )
    rec_seams = summary.get("n11_seam_counts_by_rig")
    require(
        isinstance(rec_seams, dict) and set(rec_seams.keys()) == set(seam_counts_n11.keys()),
        f"Bad summary.n11_seam_counts_by_rig keys: {rec_seams!r}",
    )
    for rig_k, exp_map in seam_counts_n11.items():
        got_map = rec_seams[rig_k]
        require(
            isinstance(got_map, dict) and set(got_map.keys()) == set(exp_map.keys()),
            f"Bad summary.n11_seam_counts_by_rig[{rig_k!r}] keys: {got_map!r}",
        )
        for seam_k, exp_cnt in exp_map.items():
            require(
                require_int(got_map[seam_k], f"summary.n11_seam_counts_by_rig.{rig_k}.{seam_k}") == exp_cnt,
                f"Bad seam count for {rig_k}.{seam_k}: {got_map[seam_k]!r} != {exp_cnt}",
            )
    require(summary.get("n12_keys") == n12_keys, f"Bad summary.n12_keys: {summary.get('n12_keys')} != {n12_keys}")
    rec_temps = summary.get("temperatures_per_case")
    require(
        isinstance(rec_temps, list)
        and len(rec_temps) == 2
        and [require_int(t, "summary.temperatures_per_case") for t in rec_temps] == [14, 22],
        f"Bad summary.temperatures_per_case: {rec_temps!r}",
    )
    require(
        summary.get("exact_integers_per_case") == ["W1", "WV1", "W2", "WV2"],
        "Bad summary.exact_integers_per_case",
    )
    require(
        require_int(summary.get("total_exact_integer_checks"), "summary.total_exact_integer_checks") == 4 * len(cases),
        "Bad summary.total_exact_integer_checks",
    )
    require(require_int(summary.get("mismatches"), "summary.mismatches") == 0, "Bad summary.mismatches")

    if not quiet:
        print(
            f"[PASS] Verified {len(cases)} high-n CPU==GPU parity cases "
            f"(25/25 option_b_core + option_c_wing_pos anchors at n=11 across all 4 seams + "
            f"5 n=12 spot checks across all 3 rigs; {4 * len(cases)}/{4 * len(cases)} exact integer matches, 0 mismatches)."
        )
    return rec


def run_replay(threads: int) -> None:
    require(1 <= threads <= 64, f"Invalid --threads: {threads}")
    merged_entries, raw_by_source = load_datasets()
    # Pre-validate every scheduled case against merged/raw datasets & coefficient SHA-256s up front
    for src, anchor_id, n, seam in SCHEDULE:
        key = f"{anchor_id}_{n}_{seam}"
        require(key in merged_entries, f"Missing key in merged dataset: {key}")
        m_ent = merged_entries[key]
        p_D = require_int(m_ent["p_D"], f"{key}.p_D")
        S_H = require_int(m_ent["S_H"], f"{key}.S_H")
        find_raw_entry(raw_by_source[src], p_D, S_H, n, seam)
        coeff_path = COEFF_DIR / m_ent["coeff_file"]
        require(coeff_path.exists(), f"Missing coefficient table: {m_ent['coeff_file']}")
        require(sha256_file(coeff_path) == m_ent["coeff_sha256"], f"Coefficient SHA-256 mismatch for {key}")
    t_start = time.monotonic()

    with tempfile.TemporaryDirectory(prefix="haldane_c2_high_n_parity_") as td:
        cpu_bin = Path(td) / "chebyshev_enclose_c2_cpu"
        compile_cmd = [
            "clang++",
            "-O3",
            "-std=c++17",
            "-pthread",
            str(CPU_SRC),
            "-o",
            str(cpu_bin),
        ]
        print("[INFO] Compiling CPU engine in temporary directory...", flush=True)
        cproc = subprocess.run(compile_cmd, capture_output=True, text=True, check=False)
        require(cproc.returncode == 0, f"clang++ failed:\n{cproc.stderr}")

        results: list[dict[str, Any]] = []
        seam_counts: dict[str, dict[str, int]] = {
            "option_b_core": {s: 0 for s in SEAM_TO_ID},
            "option_c_wing_pos": {s: 0 for s in SEAM_TO_ID},
            "option_c_wing_neg": {s: 0 for s in SEAM_TO_ID},
        }

        for idx, (src, anchor_id, n, seam) in enumerate(SCHEDULE, 1):
            key = f"{anchor_id}_{n}_{seam}"
            require(key in merged_entries, f"Missing key in merged dataset: {key}")
            m_ent = merged_entries[key]

            p_D = require_int(m_ent["p_D"], f"{key}.p_D")
            S_H = require_int(m_ent["S_H"], f"{key}.S_H")
            E_num = require_int(m_ent["E_num"], f"{key}.E_num")
            W = require_int(m_ent["W"], f"{key}.W")
            K = require_int(m_ent["K"], f"{key}.K")
            Q_bits = require_int(m_ent["Q_bits"], f"{key}.Q_bits")
            coeff_file = m_ent["coeff_file"]
            coeff_path = COEFF_DIR / coeff_file
            require(coeff_path.exists(), f"Missing coefficient table: {coeff_file}")
            actual_coeff_sha = sha256_file(coeff_path)
            require(
                actual_coeff_sha == m_ent["coeff_sha256"],
                f"Coefficient SHA-256 mismatch for {key}: {coeff_file}",
            )

            r_ent = find_raw_entry(raw_by_source[src], p_D, S_H, n, seam)

            cmd = [
                str(cpu_bin),
                str(n),
                str(SEAM_TO_ID[seam]),
                str(p_D),
                str(S_H),
                str(E_num),
                str(W),
                str(K),
                str(Q_bits),
                str(coeff_path),
                "--threads",
                str(threads),
            ]
            proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
            require(proc.returncode == 0, f"CPU replay failed for {key}:\n{proc.stderr}")
            parsed = parse_cpu_result(proc.stdout)

            require(parsed["total_mult"] == 3**n, f"total_mult mismatch for {key}")
            for fld, expected_val in (
                ("n", n),
                ("seam", SEAM_TO_ID[seam]),
                ("p_D", p_D),
                ("S_H", S_H),
                ("E_num", E_num),
                ("W", W),
                ("K", K),
                ("Q_bits", Q_bits),
            ):
                require(parsed[fld] == expected_val, f"Parameter echo mismatch on {key}.{fld}")

            matches_merged = True
            matches_raw = True
            for fld in ("W1", "WV1", "W2", "WV2"):
                cpu_v = require_int(parsed[fld], f"cpu.{key}.{fld}")
                m_v = require_int(m_ent[fld], f"merged.{key}.{fld}")
                r_v = require_int(r_ent[fld], f"raw.{key}.{fld}")
                if cpu_v != m_v:
                    matches_merged = False
                if cpu_v != r_v:
                    matches_raw = False
            require(
                matches_merged and matches_raw,
                f"BIT-EXACT MISMATCH on {key} (matches_merged={matches_merged}, matches_raw={matches_raw})",
            )

            if n == 11:
                seam_counts[src][seam] += 1

            D_frac = Fraction(p_D, S_H)
            D_str = f"{D_frac.numerator}/{D_frac.denominator}"
            rec_item = {
                "key": key,
                "source_label": src,
                "source_file": RAW_PATHS[src].relative_to(ROOT).as_posix(),
                "anchor_id": anchor_id,
                "p_D": p_D,
                "S_H": S_H,
                "D_rational": D_str,
                "n": n,
                "seam": seam,
                "E_num": E_num,
                "W": W,
                "K": K,
                "Q_bits": Q_bits,
                "b1": 14,
                "b2": 22,
                "coeff_file": coeff_file,
                "coeff_sha256": actual_coeff_sha,
                "total_mult": int(parsed["total_mult"]),
                "W1": int(parsed["W1"]),
                "WV1": int(parsed["WV1"]),
                "W2": int(parsed["W2"]),
                "WV2": int(parsed["WV2"]),
                "cpu_elapsed_s": round(float(parsed["elapsed_s"]), 3),
                "matches_merged": True,
                "matches_raw": True,
                "all_4_bit_exact": True,
            }
            results.append(rec_item)
            print(
                f"[{idx:02d}/{len(SCHEDULE)}] {key:16s} ({src:17s}) "
                f"PASS bit-exact W1/WV1/W2/WV2 ({rec_item['cpu_elapsed_s']:.2f}s)",
                flush=True,
            )

    total_elapsed = round(time.monotonic() - t_start, 3)
    receipt = {
        "schema": "rs9-haldane-c2-high-n-cpu-gpu-parity-v1",
        "author": "Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)",
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "engine_source": "scripts/chebyshev_enclose_c2_cpu.cpp",
        "compile_flags": "clang++ -O3 -std=c++17 -pthread",
        "threads": threads,
        "total_elapsed_s": total_elapsed,
        "input_sha256": {
            "scripts/chebyshev_enclose_c2_cpu.cpp": sha256_file(CPU_SRC),
            "results/enclosures_c2_option_c.json": sha256_file(MERGED_PATH),
            "results/enclosures_c2_macro.json": sha256_file(RAW_PATHS["option_b_core"]),
            "results/enclosures_wing_pos.json": sha256_file(RAW_PATHS["option_c_wing_pos"]),
            "results/enclosures_wing_neg.json": sha256_file(RAW_PATHS["option_c_wing_neg"]),
        },
        "summary": {
            "total_cases": len(results),
            "n11_cases": sum(1 for r in results if r["n"] == 11),
            "n12_cases": sum(1 for r in results if r["n"] == 12),
            "option_b_core_n11_anchors_covered": len(
                {r["anchor_id"] for r in results if r["source_label"] == "option_b_core" and r["n"] == 11}
            ),
            "option_c_wing_pos_n11_anchors_covered": len(
                {r["anchor_id"] for r in results if r["source_label"] == "option_c_wing_pos" and r["n"] == 11}
            ),
            "n11_seam_counts_by_rig": {
                "option_b_core": seam_counts["option_b_core"],
                "option_c_wing_pos": seam_counts["option_c_wing_pos"],
            },
            "n12_keys": [r["key"] for r in results if r["n"] == 12],
            "temperatures_per_case": [14, 22],
            "exact_integers_per_case": ["W1", "WV1", "W2", "WV2"],
            "total_exact_integer_checks": 4 * len(results),
            "mismatches": 0,
        },
        "all_bit_exact": True,
        "cases": results,
    }
    def _pack_flock(lock_type: int) -> bytes:
        if sys.platform == "darwin":
            return struct.pack("qqihh", 0, 0, 0, lock_type, os.SEEK_SET)
        return struct.pack("hhqqi", lock_type, os.SEEK_SET, 0, 0, 0)

    lock_path = _canonical_lock_path(ROOT)
    lock_fh = open(lock_path, "a+", encoding="utf-8")
    try:
        try:
            fcntl.fcntl(lock_fh.fileno(), fcntl.F_SETLK, _pack_flock(fcntl.F_WRLCK))
        except BlockingIOError:
            raise SystemExit(f"ERROR: Another packaging/build/stamp process holds exclusive lock {lock_path}")
        _require_no_symlink_in_relpath(ROOT, RECEIPT_PATH.relative_to(ROOT))
        RECEIPT_PATH.parent.mkdir(parents=True, exist_ok=True)
        fd, tmp_name = tempfile.mkstemp(
            prefix=f".{RECEIPT_PATH.stem}.{os.getpid()}.",
            suffix=".tmp",
            dir=str(RECEIPT_PATH.parent),
        )
        tmp_out = Path(tmp_name)
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fh.write(json.dumps(receipt, indent=2) + "\n")
                fh.flush()
            os.replace(tmp_out, RECEIPT_PATH)
        except BaseException:
            if tmp_out.exists():
                try:
                    tmp_out.unlink()
                except OSError:
                    pass
            raise
    finally:
        try:
            fcntl.fcntl(lock_fh.fileno(), fcntl.F_SETLK, _pack_flock(fcntl.F_UNLCK))
        except OSError:
            pass
        lock_fh.close()
    print(
        f"\n[DONE] Wrote {RECEIPT_PATH.relative_to(ROOT)} — "
        f"{len(results)}/{len(results)} cases ({4 * len(results)}/{4 * len(results)} exact integers) "
        f"BIT-EXACT in {total_elapsed:.2f}s!",
        flush=True,
    )


def main() -> None:
    ap = argparse.ArgumentParser(description="High-n bit-exact CPU==GPU parity verifier for Option C.")
    ap.add_argument("--check", action="store_true", help="Read-only check of saved receipt against frozen datasets.")
    ap.add_argument("--threads", type=int, default=16, help="Worker threads for CPU replay (default: 16).")
    args = ap.parse_args()
    if args.check:
        verify_receipt_readonly()
    else:
        run_replay(args.threads)


if __name__ == "__main__":
    main()
