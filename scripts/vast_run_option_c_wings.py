#!/usr/bin/env python3
"""
Remote Multi-GPU Execution Driver for Option C Wing Enclosures (RS9-1480).
Stdlib-only on VM. Supports per-anchor S_H (200 and 400).
Runs mandatory 40/40 bit-exact GPU==CPU parity gate (n=4..8, all 4 seams) on two anchors
from the assigned wing batch (always covering S_H=400 on neg wing!) before running n=11..14.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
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


def run_parity_gate(cpu_bin: Path, cuda_bin: Path, manifest: dict, coeff_dir: Path,
                    ngpus: int, parity_aids: list[str]) -> list[dict]:
    print(f"\n=== MANDATORY BIT-EXACT GPU-vs-CPU PARITY GATE (n=4..8, all 4 seams, anchors={parity_aids}) ===", flush=True)
    records = []
    Q_bits = int(manifest["Q_bits"])
    for aid in parity_aids:
        a_info = manifest["anchors"][aid]
        p_D = int(a_info["p_D"])
        S_H = int(a_info["S_H"])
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
                    raise RuntimeError(f"PARITY FAILURE at {aid}, n={n}, seam={seam}!\nCPU={o_cpu}\nGPU={o_gpu}")
                records.append({"anchor_id": aid, "p_D": p_D, "S_H": S_H, "n": n, "seam": seam, "match": True, **o_gpu})
        print(f"  [PASS] {aid} (D={p_D/S_H:+.4f}): 20/20 bit-exact GPU==CPU!", flush=True)
    print(f"[ALL PASS] {len(records)}/{len(records)} bit-exact GPU-vs-CPU parity checks passed!\n", flush=True)
    return records


def sanity_check_vals(aid: str, n: int, seam: str, vals: dict[str, int]) -> None:
    W1, WV1, W2, WV2 = vals["W1"], vals["WV1"], vals["W2"], vals["WV2"]
    max_W = (3 ** n) * (1 << 176)
    if not (0 < W2 < W1 < max_W):
        raise RuntimeError(
            f"HARDWARE/MAGNITUDE SANITY FAILURE at {aid} n={n} {seam}: "
            f"W1={W1} (len {len(str(W1))}), W2={W2} (len {len(str(W2))}), max_W={max_W}"
        )
    if not (0 <= WV2 <= WV1 and WV1 <= n * W1 and WV2 <= n * W2):
        raise RuntimeError(
            f"WV BOUND SANITY FAILURE at {aid} n={n} {seam}: "
            f"W1={W1}, WV1={WV1}, W2={W2}, WV2={WV2}"
        )
    if len(str(W1)) > 56 or len(str(W2)) > 56:
        raise RuntimeError(
            f"BIT-FLIP DIGIT LENGTH ANOMALY at {aid} n={n} {seam}: "
            f"len(W1)={len(str(W1))}, len(W2)={len(str(W2))}"
        )


def run_all_gpu_consistency_gate(cuda_bin: Path, manifest: dict, coeff_dir: Path,
                                 ngpus: int, aid: str) -> list[dict]:
    """Run n=12 seam=I simultaneously on EVERY individual GPU (CUDA_VISIBLE_DEVICES=0..ngpus-1)
    and assert ALL GPUs agree BIT-FOR-BIT. Catches any single faulty GPU/VRAM before full run."""
    print(f"\n=== ALL-{ngpus}-GPU BIT-EXACT CONSISTENCY GATE (n=12 I, anchor={aid}, parallel per GPU) ===", flush=True)
    Q_bits = int(manifest["Q_bits"])
    a_info = manifest["anchors"][aid]
    p_D = int(a_info["p_D"])
    S_H = int(a_info["S_H"])
    c_info = a_info["by_n"]["12"]
    E_num, W, K = int(c_info["E_num"]), int(c_info["W"]), int(c_info["K"])
    cf = coeff_dir / c_info["coeff_file"]
    cmd = [
        str(cuda_bin), "12", "0", str(p_D), str(S_H),
        str(E_num), str(W), str(K), str(Q_bits), str(cf),
        "--num-gpus", "1",
    ]
    procs = []
    for g in range(ngpus):
        env = dict(os.environ)
        env["CUDA_VISIBLE_DEVICES"] = str(g)
        procs.append((g, subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env)))
    results = []
    for g, p in procs:
        out, err = p.communicate()
        if p.returncode != 0:
            raise RuntimeError(f"GPU {g} failed n=12 consistency check (rc={p.returncode}): {err}")
        vals = parse_output(out)
        sanity_check_vals(aid, 12, "I", vals)
        results.append({"gpu": g, **vals})
        print(f"  GPU {g}: W1={vals['W1']}  WV1={vals['WV1']}", flush=True)
    ref = {k: results[0][k] for k in ("W1", "WV1", "W2", "WV2")}
    for r in results[1:]:
        cur = {k: r[k] for k in ("W1", "WV1", "W2", "WV2")}
        if cur != ref:
            raise RuntimeError(
                f"HARDWARE FAULT: GPU {r['gpu']} disagreed with GPU 0 on n=12 I!\nGPU0={ref}\nGPU{r['gpu']}={cur}"
            )
    print(f"[ALL PASS] All {ngpus}/{ngpus} GPUs agree BIT-FOR-BIT on n=12 I ({aid})!\n", flush=True)
    return results


def save_atomic(path: Path, data: dict) -> None:
    tmp = path.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(data, indent=2))
    os.replace(tmp, path)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--workdir", type=Path, default=Path("."))
    ap.add_argument("--manifest", type=Path, default=Path("c2_option_c_wings_manifest.json"))
    ap.add_argument("--out", type=Path, default=Path("enclosures_wing.json"))
    ap.add_argument("--wing", choices=["neg", "pos", "all"], required=True)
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

    if args.wing == "neg":
        aid_order = manifest["order_neg_wing"]
        parity_aids = ["-30_200", "-59_400"]
    elif args.wing == "pos":
        aid_order = manifest["order_pos_wing"]
        parity_aids = ["+33_200", "+50_200"]
    else:
        aid_order = manifest["order_neg_wing"] + manifest["order_pos_wing"]
        parity_aids = ["-59_400", "+50_200"]

    if out_path.exists():
        state = json.loads(out_path.read_text())
        print(f"[RESUME] Loaded {len(state.get('entries', {}))} existing entries from {out_path}", flush=True)
    else:
        state = {
            "wing": args.wing,
            "Q_bits": manifest["Q_bits"],
            "b1": manifest["b1"],
            "b2": manifest["b2"],
            "gpu_desc": gpu_desc,
            "ngpus": ngpus,
            "parity_gate": [],
            "entries": {},
        }

    if not state.get("parity_gate"):
        state["parity_gate"] = run_parity_gate(cpu_bin, cuda_bin, manifest, coeff_dir, ngpus, parity_aids)
        save_atomic(out_path, state)

    if not state.get("all_gpu_gate"):
        state["all_gpu_gate"] = run_all_gpu_consistency_gate(cuda_bin, manifest, coeff_dir, ngpus, aid_order[0])
        save_atomic(out_path, state)

    Q_bits = int(manifest["Q_bits"])
    b1, b2 = int(manifest["b1"]), int(manifest["b2"])

    for a_idx, aid in enumerate(aid_order):
        a_info = manifest["anchors"][aid]
        p_D = int(a_info["p_D"])
        S_H = int(a_info["S_H"])
        t_anchor = time.monotonic()
        print(f"\n=== Wing({args.wing}) Anchor {a_idx + 1}/{len(aid_order)}: {aid} (D={p_D/S_H:+.4f}) ===", flush=True)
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
                sanity_check_vals(aid, n, seam, vals)
                dt = round(time.monotonic() - t0, 3)
                state["entries"][rkey] = {
                    "resume_key": rkey,
                    "anchor_id": aid,
                    "p_D": p_D, "S_H": S_H, "E_num": E_num, "W": W, "K": K, "Q_bits": Q_bits,
                    "b1": b1, "b2": b2, "coeff_file": c_info["coeff_file"], "coeff_sha256": c_sha,
                    "trunc1_str": c_info["trunc1_str"], "trunc2_str": c_info["trunc2_str"],
                    "n": n, "seam": seam, "elapsed_s": dt,
                    **vals,
                }
                save_atomic(out_path, state)
                if n >= 11:
                    print(f"  n={n:2d} {seam:2s}: {dt:7.2f}s  W1={vals['W1']}  WV1={vals['WV1']}", flush=True)
        print(f"[ANCHOR DONE] {aid} finished in {time.monotonic() - t_anchor:.1f}s "
              f"(total elapsed {(time.monotonic() - t_start)/60:.1f} min)", flush=True)

    print(f"\n[WING DONE] Wing({args.wing}) completed {len(aid_order)} anchors ({len(state['entries'])} entries) "
          f"in {(time.monotonic() - t_start)/60:.2f} min!", flush=True)


if __name__ == "__main__":
    main()
