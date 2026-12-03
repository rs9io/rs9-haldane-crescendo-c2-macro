#!/usr/bin/env python3
"""
Remote Multi-GPU Execution Driver for Haldane Crescendo 2 Macroscopic Band (RS9-1480).
Runs on a Vast.ai multi-GPU VM using pre-generated 60-digit-Arb Chebyshev coefficient tables
and certified Cholesky shifts (zero external Python dependencies on the VM — stdlib only!).

Guarantees:
  1. Compiles BOTH chebyshev_enclose_c2_cuda.cu (nvcc -O3) AND chebyshev_enclose_c2_cpu.cpp (g++ -O3).
  2. Runs a mandatory BIT-EXACT GPU-vs-CPU parity gate across n = 4..8, all 4 seams {I, Rz, R4, Rx},
     at BOTH negative (p_D = -10) and positive (p_D = +10) anchors, verifying bit-for-bit equality
     on ALL FOUR 256-bit integers (W1, WV1, W2, WV2) before running any large ring!
  3. Uses full immutable resume keys binding (p_D, S_H, E_num, W, K, Q_bits, b1, b2, coeff_sha256, n, seam).
  4. Executes Option A ([-0.050, +0.050], 5 anchors) FIRST as a complete checkpointed subset,
     then executes the 10 Option B wing anchors ([-0.100, +0.150], 15 anchors total).
  5. Writes results incrementally with atomic flush after every single (anchor, n, seam) job.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

SEAMS = ("I", "Rz", "R4", "Rx")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_output(stdout: str) -> dict[str, int]:
    m = re.search(r"W1=(\d+)\s+WV1=(\d+)\s+W2=(\d+)\s+WV2=(\d+)", stdout)
    if not m:
        raise RuntimeError(f"Failed to parse W1/WV1/W2/WV2 from output:\n{stdout}")
    return {
        "W1": int(m.group(1)),
        "WV1": int(m.group(2)),
        "W2": int(m.group(3)),
        "WV2": int(m.group(4)),
    }


def detect_gpu_info() -> tuple[int, str]:
    r = subprocess.run(
        ["nvidia-smi", "--query-gpu=name,memory.total", "--format=csv,noheader"],
        capture_output=True, text=True, check=True,
    )
    lines = [ln.strip() for ln in r.stdout.splitlines() if ln.strip()]
    return len(lines), "; ".join(lines)


def build_binaries(workdir: Path) -> tuple[Path, Path]:
    cpu_src = workdir / "chebyshev_enclose_c2_cpu.cpp"
    cuda_src = workdir / "chebyshev_enclose_c2_cuda.cu"
    cpu_bin = workdir / "chebyshev_enclose_c2_cpu"
    cuda_bin = workdir / "chebyshev_enclose_c2_cuda"

    print("[BUILD] Compiling CPU binary...", flush=True)
    subprocess.run(
        ["g++", "-O3", "-std=c++17", "-pthread", "-Wall", "-Wextra", str(cpu_src), "-o", str(cpu_bin)],
        check=True,
    )

    # Detect compute capability for optimal nvcc arch
    cap = subprocess.run(
        ["nvidia-smi", "--query-gpu=compute_cap", "--format=csv,noheader"],
        capture_output=True, text=True, check=True,
    ).stdout.splitlines()[0].strip().replace(".", "")
    print(f"[BUILD] Compiling CUDA binary for sm_{cap}...", flush=True)
    subprocess.run(
        ["nvcc", "-O3", "-std=c++17", f"-arch=sm_{cap}", "-Xcompiler", "-pthread",
         str(cuda_src), "-o", str(cuda_bin)],
        check=True,
    )
    return cpu_bin, cuda_bin


def run_parity_gate(cpu_bin: Path, cuda_bin: Path, manifest: dict, coeff_dir: Path, ngpus: int) -> list[dict]:
    """Mandatory bit-exact GPU-vs-CPU parity gate on n=4..8, all 4 seams, p_D in {-10, +10}."""
    print("\n=== MANDATORY BIT-EXACT GPU-vs-CPU PARITY GATE (n=4..8, all 4 seams, p_D=-10 & +10) ===", flush=True)
    records = []
    S_H = int(manifest["S_H"])
    Q_bits = int(manifest["Q_bits"])
    b1, b2 = int(manifest["b1"]), int(manifest["b2"])

    for p_D in (-10, 10):
        a_info = manifest["anchors"][str(p_D)]
        for n in (4, 5, 6, 7, 8):
            c_info = a_info["by_n"][str(n)]
            E_num = int(c_info["E_num"])
            W = int(c_info["W"])
            K = int(c_info["K"])
            cf = coeff_dir / c_info["coeff_file"]
            if sha256_file(cf) != c_info["coeff_sha256"]:
                raise RuntimeError(f"SHA mismatch for {cf}")
            for s_idx, seam in enumerate(SEAMS):
                base_args = [str(n), str(s_idx), str(p_D), str(S_H), str(E_num), str(W), str(K), str(Q_bits), str(cf)]
                r_cpu = subprocess.run([str(cpu_bin)] + base_args + ["--threads", "4"], capture_output=True, text=True, check=True)
                r_gpu = subprocess.run([str(cuda_bin)] + base_args + ["--num-gpus", str(ngpus)], capture_output=True, text=True, check=True)
                o_cpu = parse_output(r_cpu.stdout)
                o_gpu = parse_output(r_gpu.stdout)
                if o_cpu != o_gpu:
                    raise RuntimeError(
                        f"BIT-EXACT PARITY FAILURE at p_D={p_D}, n={n}, seam={seam}!\n"
                        f"  CPU={o_cpu}\n  GPU={o_gpu}"
                    )
                records.append({"p_D": p_D, "n": n, "seam": seam, "match": True, **o_gpu})
        print(f"  [PASS] p_D={p_D:+d}: 20/20 bit-exact GPU==CPU (W1, WV1, W2, WV2)!", flush=True)
    print(f"[ALL PASS] {len(records)}/{len(records)} bit-exact GPU-vs-CPU parity checks passed!\n", flush=True)
    return records


def save_atomic(path: Path, data: dict) -> None:
    tmp = path.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(data, indent=2))
    os.replace(tmp, path)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--workdir", type=Path, default=Path("."))
    ap.add_argument("--manifest", type=Path, default=Path("c2_job_manifest.json"))
    ap.add_argument("--out", type=Path, default=Path("enclosures_c2_macro.json"))
    ap.add_argument("--only-batch", choices=["all", "option_a", "option_b_wings"], default="all")
    ap.add_argument("--max-n", type=int, default=14)
    args = ap.parse_args()

    t_start = time.monotonic()
    workdir = args.workdir.resolve()
    manifest = json.loads((workdir / args.manifest).read_text())
    coeff_dir = workdir / "cheb_coeffs_c2"
    out_path = workdir / args.out

    ngpus, gpu_desc = detect_gpu_info()
    print(f"[ENV] Detected {ngpus} GPU(s): {gpu_desc}", flush=True)
    cpu_bin, cuda_bin = build_binaries(workdir)

    if out_path.exists():
        state = json.loads(out_path.read_text())
        print(f"[RESUME] Loaded {len(state.get('entries', {}))} existing entries from {out_path}", flush=True)
    else:
        state = {
            "S_H": manifest["S_H"],
            "Q_bits": manifest["Q_bits"],
            "b1": manifest["b1"],
            "b2": manifest["b2"],
            "gpu_desc": gpu_desc,
            "ngpus": ngpus,
            "parity_gate": [],
            "entries": {},
        }

    if not state.get("parity_gate"):
        state["parity_gate"] = run_parity_gate(cpu_bin, cuda_bin, manifest, coeff_dir, ngpus)
        save_atomic(out_path, state)

    S_H = int(manifest["S_H"])
    Q_bits = int(manifest["Q_bits"])
    b1, b2 = int(manifest["b1"]), int(manifest["b2"])

    if args.only_batch == "option_a":
        p_d_order = manifest["order_option_a"]
    elif args.only_batch == "option_b_wings":
        p_d_order = manifest["order_option_b_wings"]
    else:
        p_d_order = manifest["order_option_a"] + manifest["order_option_b_wings"]

    for a_idx, p_D in enumerate(p_d_order):
        a_info = manifest["anchors"][str(p_D)]
        t_anchor = time.monotonic()
        print(f"\n=== Anchor {a_idx + 1}/{len(p_d_order)}: p_D={p_D:+d} (D={p_D/S_H:+.3f}) ===", flush=True)
        for n in range(4, args.max_n + 1):
            c_info = a_info["by_n"][str(n)]
            E_num = int(c_info["E_num"])
            W = int(c_info["W"])
            K = int(c_info["K"])
            cf = coeff_dir / c_info["coeff_file"]
            c_sha = c_info["coeff_sha256"]
            if sha256_file(cf) != c_sha:
                raise RuntimeError(f"Coeff SHA mismatch: {cf}")
            for s_idx, seam in enumerate(SEAMS):
                rkey = f"pD{p_D:+d}_SH{S_H}_E{E_num}_W{W}_K{K}_Q{Q_bits}_b{b1}_{b2}_c{c_sha[:12]}_n{n}_{seam}"
                if rkey in state["entries"]:
                    continue
                t0 = time.monotonic()
                cmd = [
                    str(cuda_bin), str(n), str(s_idx), str(p_D), str(S_H),
                    str(E_num), str(W), str(K), str(Q_bits), str(cf),
                    "--num-gpus", str(ngpus),
                ]
                res = subprocess.run(cmd, capture_output=True, text=True, check=True)
                vals = parse_output(res.stdout)
                dt = round(time.monotonic() - t0, 3)
                state["entries"][rkey] = {
                    "resume_key": rkey,
                    "p_D": p_D, "S_H": S_H, "E_num": E_num, "W": W, "K": K, "Q_bits": Q_bits,
                    "b1": b1, "b2": b2, "coeff_file": c_info["coeff_file"], "coeff_sha256": c_sha,
                    "trunc1_str": c_info["trunc1_str"], "trunc2_str": c_info["trunc2_str"],
                    "n": n, "seam": seam, "elapsed_s": dt,
                    **vals,
                }
                save_atomic(out_path, state)
                if n >= 11:
                    print(f"  n={n:2d} {seam:2s}: {dt:7.2f}s  W1={vals['W1']}  WV1={vals['WV1']}", flush=True)
        print(f"[ANCHOR DONE] p_D={p_D:+d} finished in {time.monotonic() - t_anchor:.1f}s "
              f"(total elapsed {(time.monotonic() - t_start)/60:.1f} min)", flush=True)

    print(f"\n[ALL DONE] Completed {len(p_d_order)} anchors ({len(state['entries'])} total entries) "
          f"in {(time.monotonic() - t_start)/60:.2f} min!", flush=True)


if __name__ == "__main__":
    main()
