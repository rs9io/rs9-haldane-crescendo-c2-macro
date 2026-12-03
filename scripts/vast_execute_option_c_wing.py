#!/usr/bin/env python3
"""
Local Orchestrator for One Option C Wing Batch ('neg' or 'pos') on Vast.ai (RS9-1480).

Safety & Accounting Guarantees:
  - Reads VAST_API_KEY from environment (never prints or logs it).
  - ONLY manages the single instance_id it creates (refuses to touch PROTECTED_INSTANCE_IDS or 63696149!).
  - Uses `setsid ... < /dev/null > remote_run.log 2>&1 &` so SSH returns immediately and local
    polling/checkpointing/budget-capping works cleanly!
  - Syncs local results/enclosures_wing_{wing}.json on every newly completed anchor.
  - Destroys ONLY its created instance in `try / finally`, verifies removal via Vast.ai API,
    and saves results/vast_billing_receipt_wing_{wing}.json.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import time
import urllib.error
import urllib.parse
import urllib.request
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
SCRIPTS_DIR = ROOT / "scripts"
RESULTS_DIR = ROOT / "results"

PROTECTED_INSTANCE_IDS = {61387079, 62468036, 63696149, 63717354}
BLACKLIST_MACHINES = {158410, 151987, 140767, 136815}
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


def vast_req(method: str, path: str, api_key: str, body: dict | None = None) -> dict:
    url = f"https://console.vast.ai/api/v0{path}"
    data = json.dumps(body).encode("utf-8") if body is not None else None
    headers = {"Authorization": f"Bearer {api_key}", "Accept": "application/json"}
    if data is not None:
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=30) as resp:
            raw = resp.read().decode("utf-8")
            return json.loads(raw) if raw.strip() else {}
    except urllib.error.HTTPError as e:
        err_body = e.read().decode("utf-8", errors="replace")
        raise RuntimeError(f"Vast API {method} {path} -> HTTP {e.code}: {err_body}") from e


def get_balance(api_key: str) -> float:
    return float(vast_req("GET", "/users/current/", api_key).get("credit", 0.0))


def find_offers(api_key: str, max_dph: float = 2.95) -> list[dict]:
    q = {
        "verified": {"eq": True}, "rentable": {"eq": True}, "rented": {"eq": False},
        "type": "on-demand", "gpu_name": {"eq": "RTX 5090"}, "num_gpus": {"eq": 4},
        "reliability": {"gte": 0.99}, "inet_down": {"gte": 500}, "disk_space": {"gte": 40},
        "dph_total": {"lte": max_dph}, "order": [["dph_total", "asc"]], "limit": 12,
    }
    res = vast_req("GET", "/bundles/?q=" + urllib.parse.quote(json.dumps(q)), api_key)
    out = []
    for o in res.get("offers", []):
        if int(o.get("machine_id") or 0) in BLACKLIST_MACHINES:
            continue
        loc = str(o.get("geolocation") or "")
        if "China" in loc or ", CN" in loc:
            continue
        if float(o.get("cuda_max_good") or 0.0) >= 12.8:
            out.append(o)
    return out


def wait_for_ssh(api_key: str, inst_id: int, timeout_s: int = 360) -> tuple[str, int]:
    t0 = time.monotonic()
    while time.monotonic() - t0 < timeout_s:
        res = vast_req("GET", f"/instances/{inst_id}/", api_key)
        inst = res.get("instances", res)
        status = inst.get("actual_status", "")
        ssh_host = inst.get("ssh_host")
        ssh_port = inst.get("ssh_port")
        if status == "running" and ssh_host and ssh_port:
            r = subprocess.run(
                ["ssh", *SSH_OPTS, "-p", str(ssh_port), f"root@{ssh_host}", "echo READY"],
                capture_output=True, text=True,
            )
            if r.returncode == 0 and "READY" in r.stdout:
                return str(ssh_host), int(ssh_port)
        print(f"  [WAIT] inst={inst_id} status={status} host={ssh_host}:{ssh_port} ({time.monotonic()-t0:.0f}s)", flush=True)
        time.sleep(8)
    raise RuntimeError(f"Timed out waiting for SSH on instance {inst_id}")


def destroy_and_verify(api_key: str, inst_id: int) -> bool:
    if inst_id in PROTECTED_INSTANCE_IDS:
        raise RuntimeError(f"REFUSING to destroy protected instance {inst_id}!")
    for attempt in range(5):
        try:
            vast_req("DELETE", f"/instances/{inst_id}/", api_key)
        except Exception as e:
            print(f"  [DESTROY] attempt {attempt + 1}: {e}", flush=True)
        time.sleep(5)
        resp = vast_req("GET", "/instances/", api_key)
        if "instances" not in resp or not isinstance(resp["instances"], list):
            print(f"  [WARN] Malformed /instances/ response while verifying destroy of {inst_id}", flush=True)
            continue
        cur = resp["instances"]
        if any(not isinstance(i, dict) or "id" not in i for i in cur):
            print(f"  [WARN] Malformed instance item while verifying destroy of {inst_id}", flush=True)
            continue
        if all(int(i.get("id", -1)) != inst_id for i in cur):
            print(f"[DESTROYED & VERIFIED] Instance {inst_id} is completely gone from Vast.ai!", flush=True)
            return True
    print(f"[WARN] Instance {inst_id} still listed after delete attempts!", flush=True)
    return False


def scp_checkpoint(host: str, port: int, remote_path: str, local_path: Path) -> tuple[int, int]:
    tmp = local_path.with_suffix(".json.tmp")
    r = subprocess.run(
        ["scp", *SSH_OPTS, "-P", str(port), f"root@{host}:{remote_path}", str(tmp)],
        capture_output=True, text=True,
    )
    if r.returncode != 0:
        return -1, -1
    data = json.loads(tmp.read_text())
    entries = data.get("entries", {})
    cnt = Counter((v["p_D"], v["S_H"]) for v in entries.values())
    n_anc = sum(1 for c in cnt.values() if c >= 44)
    tmp.replace(local_path)
    return n_anc, len(entries)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--wing", choices=["neg", "pos"], required=True)
    ap.add_argument("--offer-id", type=int, default=0)
    ap.add_argument("--budget-cap", type=float, required=True)
    ap.add_argument("--poll-s", type=int, default=180)
    args = ap.parse_args()

    api_key = os.environ.get("VAST_API_KEY", "").strip()
    if not api_key:
        raise SystemExit("VAST_API_KEY must be set in environment!")

    manifest = json.loads((DATA_DIR / "c2_option_c_wings_manifest.json").read_text())
    target_anchors = len(manifest["order_neg_wing"] if args.wing == "neg" else manifest["order_pos_wing"])

    bal_start = get_balance(api_key)
    print(f"[START wing={args.wing}] target_anchors={target_anchors} budget_cap=${args.budget_cap:.2f} bal=${bal_start:.2f}", flush=True)

    # Select offer
    offers = find_offers(api_key)
    chosen = None
    if args.offer_id:
        for o in offers:
            if int(o["id"]) == args.offer_id:
                chosen = o
                break
        if chosen is None:
            print(f"[WARN] Requested offer {args.offer_id} unavailable; falling back to best verified offer.", flush=True)
    if chosen is None:
        if not offers:
            raise RuntimeError("No verified 4x RTX 5090 offer available under cap!")
        chosen = offers[0]

    offer_id = int(chosen["id"])
    dph = float(chosen["dph_total"])
    image = "nvidia/cuda:12.8.1-devel-ubuntu22.04"
    print(f"[RENT] Creating 4x RTX 5090 offer={offer_id} dph=${dph:.4f}/hr loc={chosen.get('geolocation')} image={image}", flush=True)

    create_res = vast_req("PUT", f"/asks/{offer_id}/", api_key, {
        "client_id": "me",
        "image": image,
        "disk": 40,
        "ssh": True,
        "direct": True,
        "label": f"rs9-1480-haldane-c2-wing-{args.wing}",
    })
    inst_id = int(create_res["new_contract"])
    if inst_id in PROTECTED_INSTANCE_IDS:
        raise RuntimeError(f"Unexpected protected ID {inst_id}")
    print(f"[CREATED] inst_id={inst_id}", flush=True)

    t_create = time.monotonic()
    out_local = RESULTS_DIR / f"enclosures_wing_{args.wing}.json"
    receipt_path = RESULTS_DIR / f"vast_billing_receipt_wing_{args.wing}.json"
    last_anc = 0
    reason = "exception"

    try:
        host, port = wait_for_ssh(api_key, inst_id, timeout_s=360)
        print(f"[SSH READY] {host}:{port} in {time.monotonic()-t_create:.1f}s", flush=True)

        # Upload workspace files
        subprocess.run(["ssh", *SSH_OPTS, "-p", str(port), f"root@{host}", "mkdir -p /root/c2_wing"], check=True)
        upload_paths = [
            SCRIPTS_DIR / "chebyshev_enclose_c2_cpu.cpp",
            SCRIPTS_DIR / "chebyshev_enclose_c2_cuda.cu",
            SCRIPTS_DIR / "vast_run_option_c_wings.py",
            DATA_DIR / "c2_option_c_wings_manifest.json",
            DATA_DIR / "cheb_coeffs_c2",
        ]
        if out_local.exists():
            upload_paths.append(out_local)
        subprocess.run(
            ["scp", "-r", *SSH_OPTS, "-P", str(port)] + [str(p) for p in upload_paths] + [f"root@{host}:/root/c2_wing/"],
            check=True,
        )
        # Verify nvidia-smi + launch fully detached (closing inherited SSH stdio fds via Popen)
        remote_out = f"enclosures_wing_{args.wing}.json"
        launch_cmd = (
            f"cd /root/c2_wing && nvidia-smi --query-gpu=name,memory.total --format=csv,noheader && "
            f"python3 -c 'import subprocess; "
            f"f=open(\"remote_run.log\",\"w\"); "
            f"p=subprocess.Popen([\"python3\",\"-u\",\"vast_run_option_c_wings.py\","
            f"\"--workdir\",\"/root/c2_wing\",\"--manifest\",\"c2_option_c_wings_manifest.json\","
            f"\"--out\",\"{remote_out}\",\"--wing\",\"{args.wing}\"],"
            f"stdin=subprocess.DEVNULL,stdout=f,stderr=subprocess.STDOUT,start_new_session=True,close_fds=True); "
            f"print(\"PID=\"+str(p.pid))'"
        )
        r_launch = subprocess.run(
            ["ssh", *SSH_OPTS, "-p", str(port), f"root@{host}", launch_cmd],
            capture_output=True, text=True, check=True,
        )
        print(f"[LAUNCHED] {r_launch.stdout.strip()}", flush=True)

        time.sleep(20)
        while True:
            elapsed_s = time.monotonic() - t_create
            est_cost = (elapsed_s / 3600.0) * dph
            bal = get_balance(api_key)

            probe = subprocess.run(
                [
                    "ssh", *SSH_OPTS, "-p", str(port), f"root@{host}",
                    "pgrep -f vast_run_option_c_wings.py >/dev/null && echo RUNNING || echo EXITED; "
                    "tail -n 3 /root/c2_wing/remote_run.log 2>/dev/null || true",
                ],
                capture_output=True, text=True,
            )
            lines = [ln.strip() for ln in (probe.stdout or "").splitlines() if ln.strip()]
            state = lines[0] if lines else "SSH_ERR"
            tail = " | ".join(lines[1:]) if len(lines) > 1 else (probe.stderr or "").strip()[:120]

            n_anc, n_ent = scp_checkpoint(host, port, f"/root/c2_wing/{remote_out}", out_local)
            if n_anc > last_anc:
                last_anc = n_anc
                print(f"  [SYNC wing={args.wing}] {n_anc}/{target_anchors} anchors ({n_ent}/{target_anchors*44} entries) -> {out_local.name}", flush=True)

            print(
                f"[POLL wing={args.wing} {time.strftime('%H:%M:%S')}] state={state} anchors={n_anc}/{target_anchors} "
                f"entries={n_ent}/{target_anchors*44} elapsed={elapsed_s/60:.1f}m est_cost=${est_cost:.2f} bal=${bal:.2f} :: {tail}",
                flush=True,
            )

            if n_anc >= target_anchors:
                time.sleep(10)
                n_anc2, n_ent2 = scp_checkpoint(host, port, f"/root/c2_wing/{remote_out}", out_local)
                last_anc = max(last_anc, n_anc2)
                print(f"[COMPLETE wing={args.wing}] All {n_anc2}/{target_anchors} anchors ({n_ent2} entries) downloaded!", flush=True)
                reason = "completed_all_anchors"
                break

            if state == "EXITED":
                n_anc2, n_ent2 = scp_checkpoint(host, port, f"/root/c2_wing/{remote_out}", out_local)
                last_anc = max(last_anc, n_anc2)
                print(f"[EXITED wing={args.wing}] Remote exited with {n_anc2}/{target_anchors} anchors ({n_ent2} entries)!", flush=True)
                reason = f"remote_exited_{n_anc2}"
                break

            if est_cost >= args.budget_cap:
                scp_checkpoint(host, port, f"/root/c2_wing/{remote_out}", out_local)
                print(f"[BUDGET CAP wing={args.wing}] est_cost=${est_cost:.2f} >= ${args.budget_cap:.2f}", flush=True)
                reason = "budget_cap_hit"
                break

            time.sleep(args.poll_s)
    finally:
        elapsed_s = time.monotonic() - t_create
        destroyed = destroy_and_verify(api_key, inst_id)
        bal_end = get_balance(api_key)
        receipt = {
            "ticket": "RS9-1480",
            "phase": f"option_c_wing_{args.wing}",
            "instance_id": inst_id,
            "offer_id": offer_id,
            "gpu_name": "RTX 5090",
            "num_gpus": 4,
            "dph_total": dph,
            "reason": reason,
            "anchors_downloaded": last_anc,
            "target_anchors": target_anchors,
            "destroyed_verified": destroyed,
            "elapsed_s": round(elapsed_s, 1),
            "elapsed_hr": round(elapsed_s / 3600.0, 4),
            "estimated_instance_cost_usd": round((elapsed_s / 3600.0) * dph, 4),
            "balance_start_usd": round(bal_start, 4),
            "balance_end_usd": round(bal_end, 4),
            "timestamp": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
        }
        receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
        print(f"[RECEIPT wing={args.wing}] {json.dumps(receipt)}", flush=True)


if __name__ == "__main__":
    main()
