#!/usr/bin/env python3
"""
Local Orchestrator for Haldane Crescendo 2 Macroscopic Band Vast.ai GPU Execution (RS9-1480).

Strict Safety & Accounting Guarantees:
  - Reads VAST_API_KEY from environment (never prints or logs it!).
  - NEVER touches pre-existing instances (only manages the exact instance_id it creates!).
  - Enforces a hard spend cap (default $20.00, well below the $25.00 auto-execute cap & $27.87 balance).
  - Uploads ONLY self-contained C++/CUDA sources, driver script, job manifest, and 13 precomputed
    60-digit-Arb Chebyshev tables (zero Python package installs needed on the VM!).
  - Downloads results/enclosures_c2_macro.json incrementally after Option A (5 anchors, [-0.050, +0.050])
    AND after every few Option B wing anchors, so work is checkpointed locally even on preemption.
  - Destroys the rented instance in a `try / finally` block, verifies it is gone from Vast.ai API,
    and records exact start/end balance & billing receipt to results/vast_billing_receipt.json.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
SCRIPTS_DIR = ROOT / "scripts"
RESULTS_DIR = ROOT / "results"

PROTECTED_INSTANCE_IDS = {61387079, 62468036}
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
    headers = {
        "Authorization": f"Bearer {api_key}",
        "Accept": "application/json",
    }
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


BLACKLIST_MACHINES = {158410, 151987, 140767}

def find_offers(api_key: str, prefer_8x: bool = True) -> list[dict]:
    candidates = [
        ("RTX 5090", 4, 2.80),
        ("RTX 4090", 8, 4.30),
        ("RTX 4090", 4, 2.10),
        ("RTX 5090", 8, 5.20),
    ]
    if not prefer_8x:
        candidates = [
            ("RTX 5090", 4, 2.80),
            ("RTX 4090", 4, 2.10),
            ("RTX 4090", 8, 4.30),
        ]
    out = []
    for gpu, ng, max_dph in candidates:
        q = {
            "verified": {"eq": True},
            "rentable": {"eq": True},
            "rented": {"eq": False},
            "type": "on-demand",
            "gpu_name": {"eq": gpu},
            "num_gpus": {"eq": ng},
            "reliability": {"gte": 0.992},
            "inet_down": {"gte": 900 if "5090" in gpu else 300},
            "disk_space": {"gte": 40},
            "dph_total": {"lte": max_dph},
            "order": [["dph_total", "asc"]],
            "limit": 10,
        }
        res = vast_req("GET", "/bundles/?q=" + urllib.parse.quote(json.dumps(q)), api_key)
        offs = res.get("offers", [])
        min_cuda = 12.8 if "5090" in gpu else 12.4
        for o in offs:
            if int(o.get("machine_id") or 0) in BLACKLIST_MACHINES:
                continue
            loc = str(o.get("geolocation") or "")
            if "China" in loc or ", CN" in loc:
                continue
            if float(o.get("cuda_max_good") or 0.0) >= min_cuda:
                out.append(o)
    if not out:
        raise RuntimeError("No suitable verified multi-GPU Vast.ai offer found under price cap!")
    return out


def wait_for_ssh(api_key: str, inst_id: int, timeout_s: int = 420) -> tuple[str, int]:
    t0 = time.monotonic()
    while time.monotonic() - t0 < timeout_s:
        res = vast_req("GET", f"/instances/{inst_id}/", api_key)
        inst = res.get("instances", res)
        status = inst.get("actual_status", "")
        ssh_host = inst.get("ssh_host")
        ssh_port = inst.get("ssh_port")
        smsg = str(inst.get("status_msg") or "").strip().splitlines()
        smsg_tail = smsg[-1][:80] if smsg else ""
        err_msg = ""
        if status == "running" and ssh_host and ssh_port:
            r = subprocess.run(
                ["ssh", *SSH_OPTS, "-p", str(ssh_port), f"root@{ssh_host}", "echo READY"],
                capture_output=True, text=True,
            )
            if r.returncode == 0 and "READY" in r.stdout:
                return str(ssh_host), int(ssh_port)
            err_msg = (r.stderr or "").strip().splitlines()[-1] if (r.stderr or "").strip() else ""
        print(f"  [WAIT] inst={inst_id} status={status} host={ssh_host}:{ssh_port} ({time.monotonic() - t0:.0f}s) {err_msg or smsg_tail}", flush=True)
        time.sleep(8)
    raise RuntimeError(f"Timed out waiting for SSH on instance {inst_id}")


def ssh_cmd(host: str, port: int, remote_cmd: str, check: bool = True, capture: bool = False):
    cmd = ["ssh", *SSH_OPTS, "-p", str(port), f"root@{host}", remote_cmd]
    return subprocess.run(cmd, check=check, capture_output=capture, text=True)


def scp_to(host: str, port: int, local_paths: list[Path], remote_dir: str) -> None:
    cmd = ["scp", "-r", *SSH_OPTS, "-P", str(port)] + [str(p) for p in local_paths] + [f"root@{host}:{remote_dir}/"]
    subprocess.run(cmd, check=True)


def scp_from(host: str, port: int, remote_path: str, local_path: Path) -> None:
    cmd = ["scp", *SSH_OPTS, "-P", str(port), f"root@{host}:{remote_path}", str(local_path)]
    subprocess.run(cmd, check=True)


def destroy_and_verify(api_key: str, inst_id: int) -> bool:
    if inst_id in PROTECTED_INSTANCE_IDS:
        raise RuntimeError(f"REFUSING to destroy protected instance {inst_id}!")
    for attempt in range(4):
        try:
            vast_req("DELETE", f"/instances/{inst_id}/", api_key)
        except Exception as e:
            print(f"  [DESTROY] attempt {attempt + 1} notice: {e}", flush=True)
        time.sleep(4)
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


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--offer-id", type=int, default=0, help="Explicit Vast.ai offer ID (0 = auto-select best)")
    ap.add_argument("--prefer-4x", action="store_true", help="Prefer 4x RTX 5090 over 8x RTX 5090")
    ap.add_argument("--budget-cap", type=float, default=20.0, help="Hard USD spend cap for this run")
    ap.add_argument("--only-batch", choices=["all", "option_a", "option_b_wings"], default="all")
    args = ap.parse_args()

    api_key = os.environ.get("VAST_API_KEY", "").strip()
    if not api_key:
        raise RuntimeError("VAST_API_KEY environment variable is required!")

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    local_out = RESULTS_DIR / "enclosures_c2_macro.json"
    local_log = RESULTS_DIR / "vast_c2_macro_remote.log"
    receipt_path = RESULTS_DIR / "vast_billing_receipt.json"

    bal_start = get_balance(api_key)
    print(f"[START] Vast.ai balance: ${bal_start:.2f} | hard spend cap: ${args.budget_cap:.2f}", flush=True)

    if args.offer_id > 0:
        offer_list = [{"id": args.offer_id, "gpu_name": "RTX 4090", "num_gpus": 4, "dph_total": 2.0}]
    else:
        offer_list = find_offers(api_key, prefer_8x=not args.prefer_4x)

    inst_id = 0
    offer_info = {}
    offer_id = 0
    image = ""
    t_rent = 0.0
    for cand in offer_list:
        offer_id = int(cand["id"])
        gpu_name = str(cand.get("gpu_name") or "")
        image = "nvidia/cuda:12.8.1-devel-ubuntu22.04" if "5090" in gpu_name else "nvidia/cuda:12.4.1-devel-ubuntu22.04"
        print(
            f"[TRY OFFER] id={offer_id}: {cand.get('num_gpus')}x {gpu_name} "
            f"${cand.get('dph_total', 0):.3f}/hr rel={cand.get('reliability')} "
            f"cuda={cand.get('cuda_max_good')} loc={cand.get('geolocation')} img={image}",
            flush=True,
        )
        t_rent = time.monotonic()
        try:
            create_resp = vast_req("PUT", f"/asks/{offer_id}/", api_key, {
                "client_id": "me",
                "image": image,
                "disk": 32,
                "runtype": "ssh",
                "ssh": True,
                "direct": True,
                "label": "rs9-1480-haldane-c2-macro",
            })
            inst_id = int(create_resp.get("new_contract") or create_resp.get("id") or 0)
            if inst_id > 0 and inst_id not in PROTECTED_INSTANCE_IDS:
                offer_info = cand
                break
        except Exception as e:
            print(f"  [SKIP OFFER {offer_id}] {e}", flush=True)
    if inst_id <= 0 or inst_id in PROTECTED_INSTANCE_IDS:
        raise RuntimeError("Failed to create Vast.ai instance on any candidate offer!")
    print(f"[RENTED] Created Vast.ai instance {inst_id} ({image})", flush=True)

    destroyed = False
    status_str = "started"
    try:
        host, port = wait_for_ssh(api_key, inst_id, timeout_s=420)
        print(f"[SSH READY] root@{host}:{port}", flush=True)

        remote_dir = "/root/c2_macro"
        ssh_cmd(host, port, f"mkdir -p {remote_dir}")
        upload_list = [
            SCRIPTS_DIR / "chebyshev_enclose_c2_cpu.cpp",
            SCRIPTS_DIR / "chebyshev_enclose_c2_cuda.cu",
            SCRIPTS_DIR / "vast_run_c2_macro.py",
            DATA_DIR / "c2_job_manifest.json",
            DATA_DIR / "cheb_coeffs_c2",
        ]
        if local_out.exists():
            upload_list.append(local_out)
        print("[UPLOAD] Transferring C++/CUDA sources, manifest, and 13 Arb Chebyshev tables...", flush=True)
        scp_to(host, port, upload_list, remote_dir)

        # Ensure python3 & g++ exist (Ubuntu 22.04 CUDA devel already has nvcc, g++, python3!)
        ssh_cmd(host, port, "which nvcc g++ python3 && nvidia-smi --query-gpu=name,compute_cap --format=csv,noheader")

        # Run remote driver in background with nohup, and monitor + sync checkpoints locally every 60s!
        run_cmd = (
            f"cd {remote_dir} && nohup python3 -u vast_run_c2_macro.py "
            f"--workdir {remote_dir} --manifest c2_job_manifest.json --out enclosures_c2_macro.json "
            f"--only-batch {args.only_batch} > remote_run.log 2>&1 < /dev/null & echo $! > remote.pid"
        )
        ssh_cmd(host, port, run_cmd)
        print("[RUNNING] Remote multi-GPU job started; polling & checkpoint-syncing every 60s...", flush=True)

        last_lines = 0
        while True:
            time.sleep(45)
            # Check budget cap
            elapsed_hr = (time.monotonic() - t_rent) / 3600.0
            bal_now = get_balance(api_key)
            spent_now = max(0.0, bal_start - bal_now)
            est_spend = elapsed_hr * float(offer_info.get("dph_total") or 4.5)

            # Check remote process & tail log
            chk = ssh_cmd(
                host, port,
                f"cd {remote_dir} && (kill -0 $(cat remote.pid) 2>/dev/null && echo ALIVE || echo EXITED) && wc -l < remote_run.log",
                check=False, capture=True,
            )
            lines_out = chk.stdout.splitlines() if chk.stdout else []
            alive = ("ALIVE" in lines_out[0]) if lines_out else True
            n_lines = int(lines_out[1].strip()) if len(lines_out) >= 2 and lines_out[1].strip().isdigit() else last_lines

            if n_lines > last_lines:
                tail = ssh_cmd(
                    host, port,
                    f"sed -n '{last_lines + 1},{n_lines}p' {remote_dir}/remote_run.log",
                    check=False, capture=True,
                )
                if tail.stdout:
                    print(tail.stdout, end="", flush=True)
                last_lines = n_lines

            # Pull checkpoint JSON locally
            subprocess.run(
                ["scp", "-q", *SSH_OPTS, "-P", str(port), f"root@{host}:{remote_dir}/enclosures_c2_macro.json", str(local_out)],
                check=False,
            )

            if not alive:
                # Download final log and final JSON
                scp_from(host, port, f"{remote_dir}/remote_run.log", local_log)
                subprocess.run(
                    ["scp", "-q", *SSH_OPTS, "-P", str(port), f"root@{host}:{remote_dir}/enclosures_c2_macro.json", str(local_out)],
                    check=False,
                )
                log_txt = local_log.read_text() if local_log.exists() else ""
                if "[ALL DONE]" in log_txt:
                    status_str = "completed"
                    print("\n[SUCCESS] Remote GPU run finished with [ALL DONE]!", flush=True)
                else:
                    status_str = "remote_exited_error"
                    print("\n[ERROR] Remote process exited without [ALL DONE]! Tail of log:", flush=True)
                    print("\n".join(log_txt.splitlines()[-30:]), flush=True)
                break

            if max(spent_now, est_spend) >= args.budget_cap:
                status_str = "budget_cap_stop"
                print(f"\n[CAP STOP] Stopping cleanly at spend ~${max(spent_now, est_spend):.2f} >= cap ${args.budget_cap:.2f}", flush=True)
                scp_from(host, port, f"{remote_dir}/remote_run.log", local_log)
                break

    finally:
        destroyed = destroy_and_verify(api_key, inst_id)
        time.sleep(5)
        bal_end = get_balance(api_key)
        elapsed_s = round(time.monotonic() - t_rent, 1)
        receipt = {
            "ticket": "RS9-1480",
            "instance_id": inst_id,
            "offer_id": offer_id,
            "gpu_name": offer_info.get("gpu_name"),
            "num_gpus": offer_info.get("num_gpus"),
            "dph_total": offer_info.get("dph_total"),
            "image": image,
            "status": status_str,
            "destroyed_verified": destroyed,
            "elapsed_s": elapsed_s,
            "elapsed_hr": round(elapsed_s / 3600.0, 4),
            "balance_start_usd": round(bal_start, 4),
            "balance_end_usd": round(bal_end, 4),
            "net_credit_delta_usd": round(bal_start - bal_end, 4),
            "estimated_instance_cost_usd": round((elapsed_s / 3600.0) * float(offer_info.get("dph_total") or 0.0), 4),
        }
        receipt_path.write_text(json.dumps(receipt, indent=2))
        print(f"[RECEIPT] Saved {receipt_path}: {json.dumps(receipt)}", flush=True)

    if status_str != "completed":
        sys.exit(1)


if __name__ == "__main__":
    main()
