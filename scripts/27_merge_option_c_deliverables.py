#!/usr/bin/env python3
"""
Deterministic Option C Deliverables Merger (RS9-1480).

Pure Python stdlib, exact Fraction parsing, zero bare `assert` statements.
1. Merges the 3 disjoint GPU enclosure datasets:
     - results/enclosures_c2_macro.json   (15 Option B core anchors)
     - results/enclosures_wing_neg.json   ( 8 Option C Neg Wing anchors)
     - results/enclosures_wing_pos.json   (10 Option C Pos Wing anchors)
   into results/enclosures_c2_option_c.json, verifying:
     - Exact 33 unique anchors matching the 33 unique endpoints of data/mps_chord_certs_all32.json
     - Exact 44 (n, seam) entries per anchor = 1,452 total entries, zero duplicates/conflicts
     - Strict magnitude/monotonicity invariants (0 < W2 < W1 < 3^n * 2^176, WV <= n*W, len <= 56)
2. Merges all 4 Vast.ai per-instance billing receipts into results/vast_billing_receipt.json,
   verifying every created instance has destroyed_verified == True and total estimated spend <= $65.00
   ($58.00 planned compute cap + outage idle accounting).

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
"""
from __future__ import annotations

import json
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
RESULTS_DIR = ROOT / "results"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"MERGE FAILURE: {msg}")


def _no_dup_pairs(pairs: list[tuple[str, object]]) -> dict:
    d: dict = {}
    for k, v in pairs:
        if k in d:
            raise RuntimeError(f"Duplicate JSON key: {k}")
        d[k] = v
    return d


def load_json_exact(path: Path) -> dict:
    require(path.exists(), f"Missing required file: {path.relative_to(ROOT)}")
    return json.loads(path.read_text(encoding="utf-8"), parse_float=F, object_pairs_hook=_no_dup_pairs)


def merge_enclosures() -> Path:
    mps = load_json_exact(DATA_DIR / "mps_chord_certs_all32.json")["chords"]
    expected_Ds: set[F] = set()
    for c in mps:
        cd = int(c["c_den"])
        ep0 = c["ep0"]["base"] if "base" in c["ep0"] else c["ep0"]
        ep1 = c["ep1"]["base"] if "base" in c["ep1"] else c["ep1"]
        expected_Ds.add(F(int(ep0["D_num"]), cd))
        expected_Ds.add(F(int(ep1["D_num"]), cd))
    require(len(expected_Ds) == 33, f"Expected 33 unique MPS endpoints, got {len(expected_Ds)}")

    sources = [
        ("option_b_core", RESULTS_DIR / "enclosures_c2_macro.json", 15),
        ("option_c_wing_neg", RESULTS_DIR / "enclosures_wing_neg.json", 8),
        ("option_c_wing_pos", RESULTS_DIR / "enclosures_wing_pos.json", 10),
    ]

    merged_entries: dict[str, dict] = {}
    seen_D_ns: dict[tuple[F, int, str], str] = {}
    by_D_counts: dict[F, int] = {}

    for label, path, exp_anc in sources:
        raw = load_json_exact(path)
        entries = raw.get("entries", {})
        src_Ds: set[F] = set()
        for k, e in entries.items():
            n = int(e["n"])
            seam = str(e["seam"])
            p_D = int(e["p_D"])
            S_H = int(e["S_H"])
            D = F(p_D, S_H)
            W1, WV1, W2, WV2 = int(e["W1"]), int(e["WV1"]), int(e["W2"]), int(e["WV2"])
            max_W = (3 ** n) * (1 << 176)
            require(0 < W2 < W1 < max_W, f"Magnitude/monotonicity fail in {label} at {k}")
            require(0 <= WV2 <= WV1 and WV1 <= n * W1 and WV2 <= n * W2, f"WV bound fail in {label} at {k}")
            require(len(str(W1)) <= 56 and len(str(W2)) <= 56, f"Digit length anomaly in {label} at {k}")

            key_tuple = (D, n, seam)
            require(key_tuple not in seen_D_ns, f"Duplicate (D={D}, n={n}, seam={seam}) across {seen_D_ns.get(key_tuple)} and {label}")
            seen_D_ns[key_tuple] = label
            canon_key = f"{p_D}_{S_H}_{n}_{seam}"
            require(canon_key not in merged_entries, f"Duplicate canonical key {canon_key}")
            merged_entries[canon_key] = {
                k2: (float(v2) if isinstance(v2, F) else v2) for k2, v2 in e.items()
            }
            src_Ds.add(D)
            by_D_counts[D] = by_D_counts.get(D, 0) + 1

        require(len(src_Ds) == exp_anc, f"{label}: expected {exp_anc} unique anchors, got {len(src_Ds)}")
        for D in src_Ds:
            require(by_D_counts[D] == 44, f"{label}: incomplete anchor D={D} ({by_D_counts[D]}/44)")

    require(set(by_D_counts.keys()) == expected_Ds,
            f"Anchor set mismatch! missing={sorted(expected_Ds - set(by_D_counts))}, extra={sorted(set(by_D_counts) - expected_Ds)}")
    require(len(merged_entries) == 33 * 44, f"Expected 1452 entries, got {len(merged_entries)}")

    # Deterministic sorted order by (D, n, seam)
    seam_ord = {"I": 0, "Rz": 1, "R4": 2, "Rx": 3}
    sorted_keys = sorted(
        merged_entries.keys(),
        key=lambda k: (
            F(int(merged_entries[k]["p_D"]), int(merged_entries[k]["S_H"])),
            int(merged_entries[k]["n"]),
            seam_ord[str(merged_entries[k]["seam"])],
        ),
    )
    out_obj = {
        "schema": "rs9-haldane-c2-option-c-enclosures-v1",
        "band": "[-3/20, +1/4]",
        "unique_anchors": 33,
        "entries_per_anchor": 44,
        "total_entries": len(sorted_keys),
        "sources": [
            {"label": lbl, "file": p.relative_to(ROOT).as_posix(), "anchors": n_anc}
            for lbl, p, n_anc in sources
        ],
        "entries": {k: merged_entries[k] for k in sorted_keys},
    }
    out_path = RESULTS_DIR / "enclosures_c2_option_c.json"
    out_path.write_text(json.dumps(out_obj, indent=2) + "\n", encoding="utf-8")
    print(f"[OK] Merged 33 unique anchors (1,452 entries) -> {out_path.relative_to(ROOT)}")
    return out_path


def merge_billing() -> Path:
    receipt_files = [
        RESULTS_DIR / "vast_billing_receipt_option_b.json",
        RESULTS_DIR / "vast_billing_receipt_wing_pos.json",
        RESULTS_DIR / "vast_billing_receipt_wing_neg.json",
        RESULTS_DIR / "vast_billing_receipt_wing_neg_aborted_hwfault.json",
    ]
    instances = []
    total_cost = F(0)
    all_destroyed = True
    seen_ids: set[int] = set()

    for rp in receipt_files:
        d = load_json_exact(rp)
        inst_id = int(d["instance_id"])
        require(inst_id not in seen_ids, f"Duplicate instance_id {inst_id}")
        seen_ids.add(inst_id)
        raw_dest = d.get("destroyed_verified")
        require(type(raw_dest) is bool, f"{rp.name}: destroyed_verified must be literal bool, got {raw_dest!r}")
        destroyed = raw_dest
        all_destroyed = all_destroyed and destroyed
        cost = F(d["estimated_instance_cost_usd"])
        total_cost += cost
        instances.append({
            "phase": str(d.get("phase", rp.stem)),
            "instance_id": inst_id,
            "gpu_name": str(d.get("gpu_name", "RTX 5090")),
            "num_gpus": int(d.get("num_gpus", 4)),
            "dph_total": float(d["dph_total"]),
            "elapsed_s": float(d["elapsed_s"]),
            "elapsed_hr": float(d["elapsed_hr"]),
            "estimated_instance_cost_usd": round(float(cost), 4),
            "anchors_downloaded": int(d.get("anchors_downloaded", 0)),
            "reason": str(d.get("reason", "")),
            "destroyed_verified": destroyed,
            "timestamp": str(d.get("timestamp", "")),
        })

    require(all_destroyed, "One or more Vast.ai instances are NOT destroyed_verified!")
    require(total_cost <= F(65, 1), f"Total estimated spend ${float(total_cost):.4f} exceeds $65.00 post-outage ceiling!")

    merged = {
        "schema": "rs9-haldane-vast-billing-receipt-v1",
        "ticket": "RS9-1480",
        "planned_budget_cap_usd": 58.0,
        "actual_audit_ceiling_usd": 65.0,
        "outage_note": "Estimated spend comprises ~$53.30 active compute across the 3 production rigs, $1.29 on aborted hardware-disagreement instance 63717382, and ~$8.40 estimated post-completion idle on 63696149 and 63717354 during a 3h local controller outage (08:49-11:48 AEDT) before recovery & destruction at 11:49-11:50 AEDT (exact remote completion timestamps were not persisted in receipts).",
        "instances_created": len(instances),
        "all_destroyed_verified": all_destroyed,
        "total_estimated_spend_usd": round(float(total_cost), 4),
        "instances": instances,
    }
    out_path = RESULTS_DIR / "vast_billing_receipt.json"
    out_path.write_text(json.dumps(merged, indent=2) + "\n", encoding="utf-8")
    print(f"[OK] Merged {len(instances)} Vast.ai billing receipts -> {out_path.relative_to(ROOT)} "
          f"(total=${float(total_cost):.2f}, all_destroyed_verified={all_destroyed})")
    return out_path


def main() -> None:
    merge_enclosures()
    merge_billing()


if __name__ == "__main__":
    main()
