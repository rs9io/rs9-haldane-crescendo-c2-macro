#!/usr/bin/env python3
"""
Standalone Bit-Exact n = 13 CPU==GPU Parity Verification across All Three Production Datasets.

Compiles scripts/chebyshev_enclose_c2_cpu.cpp into a temporary directory (auto-removed on exit)
and replays three n = 13 production entries spanning all three production datasets, both band
endpoints (D = -3/20 and D = +1/4), the isotropic point (D = 0), and seams {I, Rz}:
  - (-30_200, n = 13, I)  at D = -3/20 from results/enclosures_wing_neg.json
  - (0_200,   n = 13, Rz) at D = 0     from results/enclosures_c2_macro.json
  - (50_200,  n = 13, I)  at D = +1/4  from results/enclosures_wing_pos.json

If the measured n = 13 runtime implies an n = 14 replay within the 1,500 s (25 min) local budget
under exact Hilbert-block scaling (~8.9x over n = 13), an additional n = 14 sample is also replayed;
otherwise the measured scaling projection is recorded cleanly in the receipt.

For every replayed entry, asserts bit-exact 256-bit integer equality of (W1, WV1, W2, WV2) covering
both inverse temperatures b in {14, 22} and both unweighted Z and diagonal-weighted V traces against
BOTH the merged dataset (results/enclosures_c2_option_c.json) and the corresponding raw dataset.

Usage:
  python3 -B packaging/verify_high_n_cpu_gpu_parity_n13.py [--threads 20]
  python3 -B packaging/verify_high_n_cpu_gpu_parity_n13.py --check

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
RECEIPT_PATH = ROOT / "packaging" / "high_n_cpu_gpu_parity_n13.json"

SEAM_TO_ID = {"I": 0, "Rz": 1, "R4": 2, "Rx": 3}

# Exact scaling ratio from n = 13 (K = 204) to n = 14 (K = 228) on S^z blocks M = 0..n:
# dim_M grows by ~2.86x, orbit reps grow by ~3*(13/14) = 2.79x, K grows by 228/204 = 1.118x -> ~8.9x.
N14_SCALE_FACTOR = 8.9
N14_BUDGET_S = 1500.0

SCHEDULE_N13: list[tuple[str, str, int, str]] = [
    ("option_b_core", "0_200", 13, "Rz"),
    ("option_c_wing_neg", "-30_200", 13, "I"),
    ("option_c_wing_pos", "50_200", 13, "I"),
]
OPTIONAL_N14_CASE: tuple[str, str, int, str] = ("option_b_core", "0_200", 14, "I")


def fail(msg: str) -> None:
    raise RuntimeError(msg)


def require(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def require_int(val: Any, label: str) -> int:
    if type(val) is not int:
        fail(f"{label} must be an exact int, got {type(val).__name__}: {val!r}")
    return val


def require_pos_num(val: Any, label: str) -> float:
    require(
        type(val) in (int, float, Fraction) and not isinstance(val, bool) and math.isfinite(float(val)) and float(val) > 0.0,
        f"Expected finite positive number for {label}, got {val!r}",
    )
    return float(val)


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


def _pack_flock(lock_type: int) -> bytes:
    if sys.platform == "darwin":
        return struct.pack("qqihh", 0, 0, 0, lock_type, os.SEEK_SET)
    return struct.pack("hhqqi", lock_type, os.SEEK_SET, 0, 0, 0)


def verify_receipt_readonly(quiet: bool = False) -> dict[str, Any]:
    require(RECEIPT_PATH.exists(), f"Missing receipt: {RECEIPT_PATH.relative_to(ROOT)}")
    rec = load_json_strict(RECEIPT_PATH)
    require(rec.get("schema") == "rs9-haldane-c2-high-n-cpu-gpu-parity-n13-v1", "Unexpected receipt schema")
    require(rec.get("all_bit_exact") is True, "Receipt all_bit_exact is not true")
    require(rec.get("engine_source") == "scripts/chebyshev_enclose_c2_cpu.cpp", "Unexpected receipt engine_source")
    require(require_int(rec.get("threads"), "threads") >= 1, "Invalid receipt threads")
    total_elapsed_s = require_pos_num(rec.get("total_elapsed_s"), "total_elapsed_s")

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
    n14_attempted = rec.get("n14_feasibility", {}).get("n14_sample_attempted")
    require(type(n14_attempted) is bool, "n14_feasibility.n14_sample_attempted must be bool")
    expected_sched = list(SCHEDULE_N13) + ([OPTIONAL_N14_CASE] if n14_attempted else [])
    require(isinstance(cases, list) and len(cases) == len(expected_sched), f"Expected {len(expected_sched)} cases in receipt")

    seen_keys: set[str] = set()
    n13_sources: set[str] = set()
    n13_seams: set[str] = set()
    coeff_sha_cache: dict[str, str] = {}
    case_elapsed_sum = 0.0

    for idx, (case, sched) in enumerate(zip(cases, expected_sched), 1):
        exp_src, exp_anchor, exp_n, exp_seam = sched
        exp_key = f"{exp_anchor}_{exp_n}_{exp_seam}"
        key = case["key"]
        require(key == exp_key, f"Schedule order/key mismatch at index {idx}: got {key!r}, expected {exp_key!r}")
        require(key not in seen_keys, f"Duplicate case in receipt: {key}")
        seen_keys.add(key)

        src = case["source_label"]
        require(src == exp_src and src in raw_by_source, f"Unexpected source_label on {key}: {src!r}")
        require(case.get("anchor_id") == exp_anchor, f"Unexpected anchor_id on {key}")
        require(
            case.get("source_file") == RAW_PATHS[src].relative_to(ROOT).as_posix(),
            f"Unexpected source_file on {key}",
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
        require(n == exp_n and seam == exp_seam, f"Unexpected (n, seam) on {key}")
        D_frac = Fraction(p_D, S_H)
        exp_D_str = f"{D_frac.numerator}/{D_frac.denominator}"
        require(case.get("D_rational") == exp_D_str, f"Bad D_rational on {key}")

        coeff_file = case.get("coeff_file")
        coeff_sha = case.get("coeff_sha256")
        require(isinstance(coeff_file, str) and coeff_file == m_ent["coeff_file"], f"Bad coeff_file on {key}")
        if coeff_file not in coeff_sha_cache:
            coeff_path = COEFF_DIR / coeff_file
            require(coeff_path.is_file(), f"Missing coefficient file on disk: {coeff_file}")
            coeff_sha_cache[coeff_file] = sha256_file(coeff_path)
        actual_csha = coeff_sha_cache[coeff_file]
        require(coeff_sha == m_ent["coeff_sha256"] == actual_csha, f"coeff_sha256 mismatch on {key}")

        r_ent = find_raw_entry(raw_by_source[src], p_D, S_H, n, seam)
        require(require_int(case["total_mult"], f"{key}.total_mult") == 3**n, f"Bad total_mult for {key}")
        for fld in ("p_D", "S_H", "n", "E_num", "W", "K", "Q_bits", "W1", "WV1", "W2", "WV2"):
            cv = require_int(case[fld], f"{key}.{fld}")
            mv = require_int(m_ent[fld], f"merged.{key}.{fld}")
            rv = require_int(r_ent[fld], f"raw.{key}.{fld}")
            require(cv == mv == rv, f"Bit-exact mismatch on {key}.{fld}")

        if n == 13:
            n13_sources.add(src)
            n13_seams.add(seam)

    require(n13_sources == {"option_b_core", "option_c_wing_neg", "option_c_wing_pos"}, "Missing n=13 dataset coverage")
    require(n13_seams == {"I", "Rz"}, "Missing n=13 seam coverage")
    require(
        total_elapsed_s >= case_elapsed_sum * 0.99,
        f"Inconsistent total_elapsed_s={total_elapsed_s} < sum(cpu_elapsed_s)={case_elapsed_sum:.3f}",
    )

    summary = rec.get("summary")
    require(isinstance(summary, dict), "Missing receipt summary object")
    require(require_int(summary.get("total_cases"), "summary.total_cases") == len(cases), "Bad summary.total_cases")
    require(require_int(summary.get("n13_cases"), "summary.n13_cases") == 3, "Bad summary.n13_cases")
    require(
        require_int(summary.get("n14_cases"), "summary.n14_cases") == (1 if n14_attempted else 0),
        "Bad summary.n14_cases",
    )
    require(
        require_int(summary.get("total_exact_integer_checks"), "summary.total_exact_integer_checks") == 4 * len(cases),
        "Bad summary.total_exact_integer_checks",
    )
    require(require_int(summary.get("mismatches"), "summary.mismatches") == 0, "Nonzero mismatches")

    if not quiet:
        print(
            f"[PASS] Verified {len(cases)} high-n parity cases in {RECEIPT_PATH.name} "
            f"(3/3 production datasets at n=13 across D in {{-3/20, 0, +1/4}}"
            f"{' + 1 n=14 case' if n14_attempted else ''}; "
            f"{4 * len(cases)}/{4 * len(cases)} exact 256-bit integer matches, 0 mismatches)."
        )
    return rec


def _run_one_case(
    cpu_bin: Path,
    merged_entries: dict[str, Any],
    raw_by_source: dict[str, dict[str, Any]],
    src: str,
    anchor_id: str,
    n: int,
    seam: str,
    threads: int,
    label_prefix: str,
) -> dict[str, Any]:
    key = f"{anchor_id}_{n}_{seam}"
    m_ent = merged_entries[key]
    p_D = require_int(m_ent["p_D"], f"{key}.p_D")
    S_H = require_int(m_ent["S_H"], f"{key}.S_H")
    E_num = require_int(m_ent["E_num"], f"{key}.E_num")
    W = require_int(m_ent["W"], f"{key}.W")
    K = require_int(m_ent["K"], f"{key}.K")
    Q_bits = require_int(m_ent["Q_bits"], f"{key}.Q_bits")
    coeff_file = m_ent["coeff_file"]
    coeff_path = COEFF_DIR / coeff_file
    actual_coeff_sha = sha256_file(coeff_path)
    require(actual_coeff_sha == m_ent["coeff_sha256"], f"Coefficient SHA-256 mismatch for {key}")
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

    for fld in ("W1", "WV1", "W2", "WV2"):
        cpu_v = require_int(parsed[fld], f"cpu.{key}.{fld}")
        m_v = require_int(m_ent[fld], f"merged.{key}.{fld}")
        r_v = require_int(r_ent[fld], f"raw.{key}.{fld}")
        require(cpu_v == m_v == r_v, f"BIT-EXACT MISMATCH on {key}.{fld}")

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
    print(
        f"{label_prefix} {key:16s} ({src:17s}) "
        f"PASS bit-exact W1/WV1/W2/WV2 ({rec_item['cpu_elapsed_s']:.2f}s)",
        flush=True,
    )
    return rec_item


def run_replay(threads: int) -> None:
    require(1 <= threads <= 64, f"Invalid --threads: {threads}")
    merged_entries, raw_by_source = load_datasets()
    for src, anchor_id, n, seam in list(SCHEDULE_N13) + [OPTIONAL_N14_CASE]:
        key = f"{anchor_id}_{n}_{seam}"
        require(key in merged_entries, f"Missing key in merged dataset: {key}")
        m_ent = merged_entries[key]
        find_raw_entry(
            raw_by_source[src],
            require_int(m_ent["p_D"], f"{key}.p_D"),
            require_int(m_ent["S_H"], f"{key}.S_H"),
            n,
            seam,
        )
        coeff_path = COEFF_DIR / m_ent["coeff_file"]
        require(coeff_path.is_file(), f"Missing coefficient table: {m_ent['coeff_file']}")
        require(sha256_file(coeff_path) == m_ent["coeff_sha256"], f"Coefficient SHA-256 mismatch for {key}")

    t_start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="haldane_c2_n13_parity_") as td:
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
        for idx, (src, anchor_id, n, seam) in enumerate(SCHEDULE_N13, 1):
            item = _run_one_case(
                cpu_bin, merged_entries, raw_by_source, src, anchor_id, n, seam, threads, f"[{idx:02d}/03]"
            )
            results.append(item)

        n13_ref_s = float(results[0]["cpu_elapsed_s"])
        projected_n14_s = round(n13_ref_s * N14_SCALE_FACTOR, 1)
        n14_attempted = projected_n14_s <= N14_BUDGET_S
        if n14_attempted:
            print(
                f"[INFO] Projected n=14 runtime ({projected_n14_s:.1f}s) <= {N14_BUDGET_S:.0f}s budget; running n=14 sample...",
                flush=True,
            )
            src, anchor_id, n, seam = OPTIONAL_N14_CASE
            results.append(
                _run_one_case(cpu_bin, merged_entries, raw_by_source, src, anchor_id, n, seam, threads, "[n=14]")
            )
            n14_info: dict[str, Any] = {
                "n14_sample_attempted": True,
                "n13_reference_key": results[0]["key"],
                "n13_reference_elapsed_s": n13_ref_s,
                "scale_factor_n13_to_n14": N14_SCALE_FACTOR,
                "projected_n14_elapsed_s": projected_n14_s,
                "budget_threshold_s": N14_BUDGET_S,
            }
        else:
            print(
                f"[INFO] Projected n=14 runtime ({projected_n14_s:.1f}s ≈ {projected_n14_s / 3600.0:.2f} hr) "
                f"> {N14_BUDGET_S:.0f}s local budget; skipping n=14 sample.",
                flush=True,
            )
            n14_info = {
                "n14_sample_attempted": False,
                "n13_reference_key": results[0]["key"],
                "n13_reference_elapsed_s": n13_ref_s,
                "scale_factor_n13_to_n14": N14_SCALE_FACTOR,
                "projected_n14_elapsed_s": projected_n14_s,
                "budget_threshold_s": N14_BUDGET_S,
                "status": "projected_runtime_exceeds_1500s_local_budget",
            }

    total_elapsed = round(time.monotonic() - t_start, 3)
    receipt = {
        "schema": "rs9-haldane-c2-high-n-cpu-gpu-parity-n13-v1",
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
        "n14_feasibility": n14_info,
        "summary": {
            "total_cases": len(results),
            "n13_cases": sum(1 for r in results if r["n"] == 13),
            "n14_cases": sum(1 for r in results if r["n"] == 14),
            "datasets_covered_n13": sorted({r["source_label"] for r in results if r["n"] == 13}),
            "seams_covered_n13": sorted({r["seam"] for r in results if r["n"] == 13}),
            "n13_keys": [r["key"] for r in results if r["n"] == 13],
            "temperatures_per_case": [14, 22],
            "exact_integers_per_case": ["W1", "WV1", "W2", "WV2"],
            "total_exact_integer_checks": 4 * len(results),
            "mismatches": 0,
        },
        "all_bit_exact": True,
        "cases": results,
    }
    # Acquire canonical workspace-wide POSIX F_WRLCK lock shared with generate_figures.py,
    # build_ship_package.py, verify_high_n_cpu_gpu_parity.py, and stamp_doi.sh before writing receipt.
    lock_dir = Path(os.path.realpath("/tmp"))
    root_hash = hashlib.sha256(str(ROOT.resolve()).encode("utf-8")).hexdigest()[:16]
    lock_path = lock_dir / f"rs9_c2_macro_stamp_{root_hash}.lock"
    lock_fh = open(lock_path, "a+", encoding="utf-8")
    try:
        fcntl.fcntl(lock_fh.fileno(), fcntl.F_SETLK, _pack_flock(fcntl.F_WRLCK))
    except BlockingIOError:
        lock_fh.close()
        raise SystemExit(f"ERROR: Another build/stamp/figure process holds exclusive lock {lock_path}")
    try:
        RECEIPT_PATH.parent.mkdir(parents=True, exist_ok=True)
        fd, tmp_name = tempfile.mkstemp(prefix=".high_n13_parity.", suffix=".tmp", dir=str(RECEIPT_PATH.parent))
        os.close(fd)
        tmp_out = Path(tmp_name)
        try:
            tmp_out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
            os.replace(tmp_out, RECEIPT_PATH)
        except BaseException:
            if tmp_out.exists():
                tmp_out.unlink()
            raise
    finally:
        try:
            fcntl.fcntl(lock_fh.fileno(), fcntl.F_SETLK, _pack_flock(fcntl.F_UNLCK))
        except OSError:
            pass
        lock_fh.close()
    print(
        f"\n[DONE] Wrote {RECEIPT_PATH.relative_to(ROOT)} — "
        f"{len(results)}/{len(results)} cases ({4 * len(results)}/{4 * len(results)} exact 256-bit integers) "
        f"BIT-EXACT in {total_elapsed:.2f}s!",
        flush=True,
    )


def main() -> None:
    ap = argparse.ArgumentParser(description="n = 13 bit-exact CPU==GPU parity verifier across all 3 datasets.")
    ap.add_argument("--check", action="store_true", help="Read-only check of saved receipt against frozen datasets.")
    ap.add_argument("--threads", type=int, default=20, help="Worker threads for CPU replay (default: 20).")
    args = ap.parse_args()
    if args.check:
        verify_receipt_readonly()
    else:
        run_replay(args.threads)


if __name__ == "__main__":
    main()
