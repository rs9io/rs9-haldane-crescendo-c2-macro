#!/usr/bin/env python3
"""
Resilient Local Monitor, Checkpointer, and Auto-Destroyer for Vast.ai Option B Instance 63696149.

Safety guarantees:
  - ONLY manages instance_id = 63696149 (explicitly refuses to touch any other ID!).
  - Reads VAST_API_KEY from environment (never prints or logs it).
  - Syncs /root/c2_macro/enclosures_c2_macro.json locally whenever a new anchor completes.
  - Enforces hard spend cap ($30.00 default) based on elapsed wall time * dph_total.
  - The instant all 15 Option B anchors complete (or remote process exits cleanly with 15 anchors),
    downloads final results/enclosures_c2_macro.json, destroys ONLY 63696149, verifies removal
    via Vast.ai API, and writes results/vast_billing_receipt_option_b.json.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RESULTS_DIR = ROOT / "results"

TARGET_INST_ID = 63696149
PROTECTED_IDS = {61387079, 62468036}
SSH_KEY = str(Path.home() / ".ssh" / "forge_ed25519")
SSH_OPTS = [
    "-i", SSH_KEY,
    "-o", "StrictHostKeyChecking=no",
    "-o", "UserKnownHostsFile=/dev/null",
    "-o", "ConnectTimeout=15",
    "-o", "BatchMode=yes",
    "-o", "ServerAliveInterval=30",
    "-o", "ServerAliveCountMax=6",
]


def vast_req(method: str, path: str, api_key: str) -> dict:
    url = f"https://console.vast.ai/api/v0{path}"
    headers = {"Authorization": f"Bearer {api_key}", "Accept": "application/json"}
    req = urllib.request.Request(url, headers=headers, method=method)
    with urllib.request.urlopen(req, timeout=30) as resp:
        raw = resp.read().decode("utf-8")
        return json.loads(raw) if raw.strip() else {}


def get_instance(api_key: str, inst_id: int) -> dict | None:
    insts = vast_req("GET", "/instances/", api_key).get("instances", [])
    for i in insts:
        if int(i.get("id", -1)) == inst_id:
            return i
    return None


def get_balance(api_key: str) -> float:
    return float(vast_req("GET", "/users/current/", api_key).get("credit", 0.0))


def destroy_and_verify(api_key: str, inst_id: int) -> bool:
    if inst_id != TARGET_INST_ID or inst_id in PROTECTED_IDS:
        raise RuntimeError(f"REFUSING to destroy non-target or protected instance {inst_id}!")
    for attempt in range(5):
        try:
            vast_req("DELETE", f"/instances/{inst_id}/", api_key)
        except Exception as e:
            print(f"  [DESTROY] attempt {attempt + 1}: {e}", flush=True)
        time.sleep(5)
        if get_instance(api_key, inst_id) is None:
            print(f"[DESTROYED & VERIFIED] Instance {inst_id} is completely gone from Vast.ai!", flush=True)
            return True
    print(f"[WARN] Instance {inst_id} still listed after 5 delete attempts!", flush=True)
    return False


from collections import Counter

def scp_checkpoint(host: str, port: int, out_path: Path) -> tuple[int, int]:
    tmp_path = out_path.with_suffix(".json.tmp")
    cmd = [
        "scp", *SSH_OPTS, "-P", str(port),
        f"root@{host}:/root/c2_macro/enclosures_c2_macro.json",
        str(tmp_path),
    ]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        return -1, -1
    data = json.loads(tmp_path.read_text())
    entries = data.get("entries", {})
    cnt = Counter(v["p_D"] for v in entries.values())
    n_anchors = sum(1 for c in cnt.values() if c >= 44)
    n_entries = len(entries)
    tmp_path.replace(out_path)
    return n_anchors, n_entries


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--budget-cap", type=float, default=30.0)
    ap.add_argument("--poll-s", type=int, default=180)
    ap.add_argument("--target-anchors", type=int, default=15)
    args = ap.parse_args()

    api_key = os.environ.get("VAST_API_KEY", "").strip()
    if not api_key:
        raise SystemExit("VAST_API_KEY must be set in environment!")

    inst = get_instance(api_key, TARGET_INST_ID)
    if inst is None:
        print(f"Instance {TARGET_INST_ID} not found (already destroyed).", flush=True)
        return

    start_date = float(inst.get("start_date") or time.time())
    dph = float(inst.get("dph_total") or 2.58)
    host = str(inst.get("ssh_host"))
    port = int(inst.get("ssh_port"))
    out_ckpt = RESULTS_DIR / "enclosures_c2_macro_ckpt.json"
    out_final = RESULTS_DIR / "enclosures_c2_macro.json"
    receipt_path = RESULTS_DIR / "vast_billing_receipt_option_b.json"

    print(f"[WATCH START] inst={TARGET_INST_ID} ({host}:{port}) dph=${dph:.4f}/hr cap=${args.budget_cap:.2f}", flush=True)
    last_n = 0
    reason = "unknown"

    try:
        while True:
            inst = get_instance(api_key, TARGET_INST_ID)
            if inst is None:
                reason = "vanished_remotely"
                print(f"[WARN] Instance {TARGET_INST_ID} disappeared!", flush=True)
                break
            dph = float(inst.get("dph_total") or dph)
            host = str(inst.get("ssh_host") or host)
            port = int(inst.get("ssh_port") or port)
            elapsed_s = max(0.0, time.time() - start_date)
            est_cost = (elapsed_s / 3600.0) * dph
            bal = get_balance(api_key)

            # Query remote status
            probe = subprocess.run(
                [
                    "ssh", *SSH_OPTS, "-p", str(port), f"root@{host}",
                    "pgrep -f vast_run_c2_macro.py >/dev/null && echo RUNNING || echo EXITED; "
                    "tail -n 3 /root/c2_macro/remote_run.log 2>/dev/null || true",
                ],
                capture_output=True, text=True,
            )
            lines = [ln.strip() for ln in (probe.stdout or "").splitlines() if ln.strip()]
            state = lines[0] if lines else "SSH_ERR"
            tail = " | ".join(lines[1:]) if len(lines) > 1 else (probe.stderr or "").strip()[:120]

            n_anc, n_ent = scp_checkpoint(host, port, out_ckpt)
            if n_anc > last_n:
                last_n = n_anc
                # Also mirror to final path whenever we advance
                out_final.write_bytes(out_ckpt.read_bytes())
                print(f"  [SYNC] Downloaded {n_anc}/{args.target_anchors} anchors ({n_ent}/{args.target_anchors*44} entries) -> {out_final.name}", flush=True)

            print(
                f"[POLL {time.strftime('%H:%M:%S')}] state={state} anchors={n_anc}/{args.target_anchors} entries={n_ent}/{args.target_anchors*44} "
                f"elapsed={elapsed_s/60:.1f}m est_cost=${est_cost:.2f} bal=${bal:.2f} :: {tail}",
                flush=True,
            )

            if n_anc >= args.target_anchors:
                # Wait a few seconds for remote script to flush final summary cleanly
                time.sleep(10)
                n_anc2, n_ent2 = scp_checkpoint(host, port, out_final)
                print(f"[COMPLETE] All {n_anc2}/{args.target_anchors} Option B anchors ({n_ent2} entries) downloaded cleanly!", flush=True)
                reason = "completed_all_anchors"
                break

            if state == "EXITED":
                n_anc2, n_ent2 = scp_checkpoint(host, port, out_final)
                print(f"[EXITED] Remote runner exited with {n_anc2}/{args.target_anchors} anchors ({n_ent2} entries)!", flush=True)
                reason = f"remote_exited_{n_anc2}_anchors"
                break

            if est_cost >= args.budget_cap:
                scp_checkpoint(host, port, out_final)
                print(f"[BUDGET CAP HIT] est_cost=${est_cost:.2f} >= ${args.budget_cap:.2f}; stopping & destroying!", flush=True)
                reason = "budget_cap_hit"
                break

            time.sleep(args.poll_s)
    finally:
        # Only destroy if we actually left the watch loop because of completion, exit, or cap!
        if reason != "unknown":
            elapsed_s = max(0.0, time.time() - start_date)
            destroyed = destroy_and_verify(api_key, TARGET_INST_ID)
            bal_end = get_balance(api_key)
            receipt = {
                "ticket": "RS9-1480",
                "phase": "option_b_15anchors",
                "instance_id": TARGET_INST_ID,
                "gpu_name": "RTX 5090",
                "num_gpus": 4,
                "dph_total": dph,
                "reason": reason,
                "anchors_downloaded": last_n,
                "destroyed_verified": destroyed,
                "elapsed_s": round(elapsed_s, 1),
                "elapsed_hr": round(elapsed_s / 3600.0, 4),
                "estimated_instance_cost_usd": round((elapsed_s / 3600.0) * dph, 4),
                "balance_end_usd": round(bal_end, 4),
                "timestamp": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
            }
            receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
            print(f"[RECEIPT] Saved {receipt_path}: {json.dumps(receipt)}", flush=True)


if __name__ == "__main__":
    main()
