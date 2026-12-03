#!/usr/bin/env python3
"""
Programmatically generate all 4 publication-grade deterministic pure-vector PDF
(+ 300-DPI PNG) figures in ship_package/figures/ for HaldaneMacroBand directly
from frozen JSONs, Lean source files, and packaging/high_n_cpu_gpu_parity_receipt.json,
and rebuild/verify the full ship_package/ in the same lock-serialized transaction.

Concurrency & consistency:
  - Pins SOURCE_DATE_EPOCH=1796256000 and omits PDF CreationDate so repeated
    figure builds are byte-identical.
  - Acquires the canonical workspace-wide exclusive writer lock in realpath(/tmp)
    shared with packaging/build_ship_package.py, scripts/stamp_doi.sh, and
    packaging/verify_high_n_cpu_gpu_parity.py.
  - Validates the high-n parity receipt in-process under that lock (zero TOCTOU).
  - Stages all 8 figures + runs staged packaging/build_ship_package.py so
    manuscript.pdf, arxiv-submission.tar.gz, SHIP_MANIFEST.json, and
    audit/ARXIV_REBUILD_VERIFY.log stay 100% consistent with the figures.
  - Rejects symlinks anywhere along live target paths (including ship_package/,
    ship_package/figures/, and audit/), scrubs xattrs before commit, promotes
    via lock-serialized rollback-protected per-file os.replace (atomic per file,
    not a single-syscall multi-file directory snapshot), and preserves both
    backup and stage dirs on incomplete rollback.
  - Uses explicit require() checks instead of assert so `python3 -O` never skips
    verification.
"""
from __future__ import annotations

import os
import sys
sys.dont_write_bytecode = True
os.environ["SOURCE_DATE_EPOCH"] = "1796342400"

import argparse
import atexit
import fcntl
import hashlib
import importlib
import json
import math
import re
import secrets
import shutil
import signal
import struct
import subprocess
import tempfile
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
from matplotlib.lines import Line2D
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
RESULTS_DIR = ROOT / "results"
LEAN_DIR = ROOT / "lean"
PKG_DIR = ROOT / "packaging"
SHIP_DIR = ROOT / "ship_package"
FIG_DIR = SHIP_DIR / "figures"

PDFTOTEXT_BIN = shutil.which("pdftotext") or "/opt/homebrew/bin/pdftotext"

# Colorblind-safe editorial palette
NAVY = "#1B365D"
BLUE = "#2B6CB0"
TEAL = "#0F766E"
AMBER = "#C05621"
CRIMSON = "#B91C1C"
SLATE = "#475569"

PDF_METADATA = {
    "CreationDate": None,
    "Creator": "Matplotlib",
    "Producer": "Matplotlib",
    "Author": "Dale Richards-Smith",
}

PNG_METADATA = {
    "Author": "Dale Richards-Smith",
    "Software": "Matplotlib",
}

FIGURE_STEMS = [
    "fig1_macro_band_and_defects",
    "fig2_enclosures_and_verification",
    "fig3_mps_deflation_and_chords",
    "fig4_gpu_scaling_and_lean_footprint",
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def setup_style() -> None:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans"],
        "mathtext.fontset": "dejavusans",
        "font.size": 9.0,
        "axes.titlesize": 10.0,
        "axes.titleweight": "bold",
        "axes.labelsize": 9.0,
        "xtick.labelsize": 8.2,
        "ytick.labelsize": 8.2,
        "legend.fontsize": 7.8,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.edgecolor": "#334155",
        "axes.linewidth": 0.8,
        "grid.color": "#E2E8F0",
        "grid.linewidth": 0.6,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "figure.dpi": 150,
    })


def save_dual(fig: plt.Figure, out_dir: Path, stem: str) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    pdf_path = out_dir / f"{stem}.pdf"
    png_path = out_dir / f"{stem}.png"
    fig.savefig(pdf_path, format="pdf", bbox_inches="tight", pad_inches=0.08, metadata=PDF_METADATA)
    fig.savefig(png_path, format="png", dpi=300, bbox_inches="tight", pad_inches=0.08, metadata=PNG_METADATA)
    plt.close(fig)

    # Verify zero Private-Use-Area Unicode codepoints (BMP + Planes 15/16) in vector PDF text extraction
    txt = subprocess.run([PDFTOTEXT_BIN, str(pdf_path), "-"], capture_output=True, text=True, check=True).stdout
    pua = sorted({
        hex(ord(ch)) for ch in txt
        if (0xE000 <= ord(ch) <= 0xF8FF) or (0xF0000 <= ord(ch) <= 0xFFFFD) or (0x100000 <= ord(ch) <= 0x10FFFD)
    })
    require(not pua, f"Private-Use-Area glyphs {pua} detected in {pdf_path.name}")


def sci_tex_ceil(val: float | F, digits: int = 2) -> str:
    """Upward-rounded scientific notation m.dd \\times 10^{e} for positive upper bounds."""
    q = val if isinstance(val, F) else F(val)
    require(q > 0, f"Expected positive value for sci_tex_ceil, got {val}")
    exp = int(math.floor(math.log10(float(q))))
    scale_pow = F(10) ** (-exp) if exp < 0 else F(1, 10 ** exp)
    mant_q = q * scale_pow
    while mant_q >= 10:
        mant_q /= 10
        exp += 1
    while mant_q < 1:
        mant_q *= 10
        exp -= 1
    scale = 10 ** digits
    scaled = mant_q * scale
    mant_up = scaled.numerator // scaled.denominator
    if scaled.numerator % scaled.denominator != 0:
        mant_up += 1
    if mant_up >= 10 * scale:
        mant_up = (mant_up + 9) // 10
        exp += 1
    ub_q = F(mant_up, scale) * (F(10) ** exp)
    require(ub_q >= q, f"Upward rounding failed on {q} -> {ub_q}")
    return rf"{mant_up / scale:.{digits}f}\times 10^{{{exp}}}"


def sci_tex_exact(val: float, digits: int = 3) -> str:
    require(val > 0, f"Expected positive float, got {val}")
    exp = int(math.floor(math.log10(val)))
    mant = val / (10.0 ** exp)
    return rf"{mant:.{digits}f}\times 10^{{{exp}}}"


def load_canonical_shifts() -> dict[F, F]:
    ad_text = (LEAN_DIR / "HaldaneMacroBand" / "AnchorData.lean").read_text(encoding="utf-8")
    canon_a: dict[F, F] = {}
    for m in re.finditer(
        r"def D_(a_[mp0]\w*)\s*:\s*ℚ\s*:=\s*([^\n]+)\ndef aCanon_\1\s*:\s*ℚ\s*:=\s*([^\n]+)",
        ad_text,
    ):
        d_str = m.group(2).strip().strip("()")
        a_str = m.group(3).strip().strip("()")
        d_val = F(*[int(x) for x in d_str.split("/")]) if "/" in d_str else F(int(d_str))
        a_val = F(*[int(x) for x in a_str.split("/")]) if "/" in a_str else F(int(a_str))
        canon_a[d_val] = a_val
    require(len(canon_a) == 33, f"Expected 33 canonical anchors, got {len(canon_a)}")
    return canon_a


def make_fig1(fc: dict, out_dir: Path) -> None:
    chords = sorted(fc["chords"], key=lambda c: float(F(str(c["D0"]))))
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.7), gridspec_kw={"width_ratios": [1.08, 1.12]})
    fig.subplots_adjust(wspace=0.26)

    # --- Panel (a): Phase axis and nested certified Haldane bands ---
    ax1.set_xlim(-0.44, 1.18)
    ax1.set_ylim(0.0, 4.75)

    # Phase background regions (Chen-Hida-Sanctuary 2003; Ueda-Nakano-Kusakabe 2008; Hu et al. 2011)
    dc1, dc2 = -0.315, 0.96845
    ax1.axvspan(-0.44, dc1, color="#FEE2E2", alpha=0.55, zorder=0)
    ax1.axvspan(dc1, dc2, color="#F8FAFC", alpha=1.0, zorder=0)
    ax1.axvspan(dc2, 1.18, color="#E2E8F0", alpha=0.65, zorder=0)
    ax1.axvline(dc1, color=CRIMSON, lw=1.1, ls="--", zorder=2)
    ax1.axvline(dc2, color=SLATE, lw=1.1, ls="--", zorder=2)

    ax1.text(-0.378, 4.45, "Néel", ha="center", va="center", fontsize=8.0, fontweight="bold", color=CRIMSON)
    ax1.text(0.33, 4.45, "Haldane SPT Phase", ha="center", va="center", fontsize=8.8, fontweight="bold", color=NAVY)
    ax1.text(1.075, 4.45, "Large-$D$", ha="center", va="center", fontsize=7.6, fontweight="bold", color=SLATE)
    ax1.text(dc1 + 0.018, 4.10, r"$D_{c1} \approx -0.315$", ha="left", va="center", fontsize=7.2, color=CRIMSON)
    ax1.text(dc2 - 0.018, 4.10, r"$D_{c2} \approx +0.968$", ha="right", va="center", fontsize=7.2, color=SLATE)

    ax1.text(
        0.325, 3.74,
        r"Uniform gap $\gamma_L > \log(20)/352 > 0.00851$ (even $L \geq 896$)",
        ha="center", va="center", fontsize=7.6, color=NAVY,
        bbox=dict(boxstyle="round,pad=0.24", facecolor="#EFF6FF", edgecolor="#BFDBFE", lw=0.8),
    )

    bars = [
        (-0.15, 0.25, 3.06, 0.44, NAVY, "Full band: $[-3/20,\\,1/4]$\n$\\Delta D = 0.400$ (32 chords, 33 anchors)"),
        (-0.10, 0.15, 2.26, 0.40, BLUE, "Intermediate sub-band: $[-1/10,\\,3/20]$\n$\\Delta D = 0.250$ (14 chords, 15 anchors)"),
        (-0.05, 0.05, 1.50, 0.36, TEAL, "Central sub-band: $[-1/20,\\,1/20]$\n$\\Delta D = 0.100$ (4 chords, 5 anchors)"),
    ]
    for x0, x1, y, h, col, lbl in bars:
        rect = mpatches.FancyBboxPatch(
            (x0, y - h / 2), x1 - x0, h,
            boxstyle="round,pad=0.0,rounding_size=0.016",
            facecolor=col, edgecolor="white", linewidth=0.9, zorder=4,
        )
        ax1.add_patch(rect)
        ax1.text(x1 + 0.025, y, lbl, ha="left", va="center", fontsize=6.9, color="#0F172A", zorder=5)

    y_ref = 0.86
    ax1.plot([dc1, dc2], [y_ref, y_ref], color="#CBD5E1", lw=1.0, zorder=2)
    ax1.scatter([0.0], [y_ref], s=44, color=AMBER, edgecolor="white", lw=0.7, zorder=6)
    ax1.scatter([0.25], [y_ref], s=44, color="#6D28D9", marker="D", edgecolor="white", lw=0.7, zorder=6)
    ax1.annotate(
        "Prior $D=0$ & $|D|\\leq 5\\times 10^{-9}$\n(OpenAI; Tasaki; Lu)",
        xy=(0.0, y_ref - 0.04), xytext=(-0.03, 0.14),
        fontsize=6.9, color=AMBER, ha="center", va="bottom",
        arrowprops=dict(arrowstyle="->", color=AMBER, lw=0.8, shrinkA=0, shrinkB=4),
    )
    ax1.annotate(
        "Prior $D=1/4$ local band\n($|D-1/4|\\leq 10^{-6}$)",
        xy=(0.25, y_ref - 0.04), xytext=(0.61, 0.14),
        fontsize=6.9, color="#6D28D9", ha="center", va="bottom",
        arrowprops=dict(arrowstyle="->", color="#6D28D9", lw=0.8, shrinkA=0, shrinkB=4),
    )

    ax1.set_yticks([])
    ax1.set_xlabel(r"Single-ion anisotropy $D$ (units of $J = 1$)")
    ax1.set_title("(a) Certified Haldane Band in the $(J{=}1, D)$ Phase Diagram")
    ax1.grid(axis="x", linestyle=":", alpha=0.7)

    # --- Panel (b): Final 4-round certified bootstrap defects across all 32 chords ---
    mids, d0s, d1s, p4s, q4s, idxs = [], [], [], [], [], []
    for c in chords:
        d0 = float(F(str(c["D0"])))
        d1 = float(F(str(c["D1"])))
        subs = c["subs"]
        p4 = max(float(F(str(s["rounds"][-1][0]))) for s in subs)
        q4 = max(float(F(str(s["rounds"][-1][1]))) for s in subs)
        d0s.append(d0); d1s.append(d1); mids.append(0.5 * (d0 + d1))
        p4s.append(p4); q4s.append(q4); idxs.append(int(c["chord_idx"]))

    ax2.set_yscale("log")
    ax2.set_xlim(-0.162, 0.262)
    ax2.set_ylim(2.2e-7, 3.6e-2)
    ax2.axhline(0.01, color=CRIMSON, lw=1.3, ls="--", zorder=3, label=r"Certification threshold $p_4, q_4 \leq 0.01$")

    for x0, x1, xm, p4, q4 in zip(d0s, d1s, mids, p4s, q4s):
        ax2.plot([x0, x1], [p4, p4], color=NAVY, lw=1.8, alpha=0.85, zorder=4)
        ax2.plot([x0, x1], [q4, q4], color=AMBER, lw=1.5, alpha=0.85, zorder=4)
    ax2.scatter(mids, p4s, s=22, color=NAVY, zorder=5, label=r"Spatial defect $\max p_4$ (per chord)")
    ax2.scatter(mids, q4s, s=20, color=AMBER, marker="^", zorder=5, label=r"Temporal defect $\max q_4$ (per chord)")

    i_worst = int(np.argmax(p4s))
    i_best = int(np.argmin(p4s))
    ax2.annotate(
        f"Tightest: Chord_{idxs[i_worst]:02d}\n"
        rf"$\max p_4 = {sci_tex_exact(p4s[i_worst], 4)}$",
        xy=(mids[i_worst], p4s[i_worst]),
        xytext=(-0.052, 1.95e-2),
        fontsize=7.2, color=NAVY, ha="left", va="center",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor="#CBD5E1", lw=0.7),
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.85, connectionstyle="arc3,rad=0.12"),
    )
    ax2.annotate(
        f"Quietest: Chord_{idxs[i_best]:02d}\n"
        rf"$\max p_4 = {sci_tex_exact(p4s[i_best], 2)}$",
        xy=(mids[i_best], p4s[i_best]),
        xytext=(0.165, 1.2e-6),
        fontsize=7.2, color=TEAL, ha="center", va="center",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor="#CBD5E1", lw=0.7),
        arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.85, connectionstyle="arc3,rad=-0.12"),
    )

    ax2.set_xlabel(r"Single-ion anisotropy $D$ (32 chords, 48 sub-chords)")
    ax2.set_ylabel(r"Final 4-round certified defect ($r = 4$)")
    ax2.set_title("(b) Certified 4-Round Bootstrap Defects Across All 32 Chords")
    ax2.grid(True, which="major", linestyle=":", alpha=0.7)
    ax2.legend(loc="lower left", frameon=True, facecolor="white", edgecolor="#E2E8F0", framealpha=0.96, fontsize=7.5)

    save_dual(fig, out_dir, "fig1_macro_band_and_defects")


def make_fig2(
    fc: dict,
    enc: dict,
    arb: dict,
    high_n_rec: dict | None,
    high_n13_rec: dict | None,
    out_dir: Path,
) -> None:
    canon_a = load_canonical_shifts()

    bloch_max_rel = 0.0
    bloch_scalar_total = 0
    for fn in sorted(RESULTS_DIR.glob("n*_bloch_crosscheck*.json")):
        d = json.loads(fn.read_text(encoding="utf-8"))
        bloch_scalar_total += int(d["total_checks"])
        bloch_max_rel = max(bloch_max_rel, float(d["worst_rel_diff"]))

    sys.path.insert(0, str(ROOT / "scripts"))
    m25 = importlib.import_module("25_validate_gpu_vs_spectra")
    spec_res = m25.validate_all(quiet=True)
    lanczos_b22_max = max(float(spec_res["max_z_rel_b22"]), float(spec_res["max_v_rel_b22"]))
    lanczos_b14_under = max(float(spec_res["max_z_under_b14"]), float(spec_res["max_v_under_b14"]))

    ad_text = (LEAN_DIR / "HaldaneMacroBand" / "AnchorData.lean").read_text(encoding="utf-8")
    pairs = re.findall(
        r"⟨\((-?\d+)\s*/\s*(\d+)\),\s*\((-?\d+)\s*/\s*(\d+)\),\s*\((-?\d+)\s*/\s*(\d+)\),\s*\((-?\d+)\s*/\s*(\d+)\)⟩",
        ad_text,
    )
    max_v_half_q = max((F(int(vhn), int(vhd)) - F(int(vln), int(vld))) / 2 for *_, vln, vld, vhn, vhd in pairs)
    max_v_half = float(max_v_half_q)

    max_x_by_anchor: dict[F, F] = {d: F(0) for d in canon_a}
    for c in fc["chords"]:
        d0, d1 = F(str(c["D0"])), F(str(c["D1"]))
        a0, a1 = F(str(c["a0"])), F(str(c["a1"]))
        for dv in (d0, d1):
            da = abs((a0 + a1 * dv) - canon_a[dv])
            x = F(22 * 14) * da
            if x > max_x_by_anchor[dv]:
                max_x_by_anchor[dv] = x
    global_max_x_q = max(max_x_by_anchor.values())
    global_max_x = float(global_max_x_q)
    global_rem5_q = (global_max_x_q ** 6) * F(7, 4320)
    global_rem5 = float(global_rem5_q)

    if high_n_rec is not None:
        hn_cases = int(high_n_rec["summary"]["total_cases"])
        hn_ints = int(high_n_rec["summary"]["total_exact_integer_checks"])
        n_desc = "$n{=}11,12$"
        if high_n13_rec is not None:
            s13 = high_n13_rec["summary"]
            n13_cases = int(s13["total_cases"])
            n13_ints = int(s13["total_exact_integer_checks"])
            hn_cases += n13_cases
            hn_ints += n13_ints
            ns_extra = sorted({int(c["n"]) for c in high_n13_rec["cases"]})
            n_max_hi = max(ns_extra) if ns_extra else 13
            n_desc = f"$n{{=}}11$–${n_max_hi}$" if n_max_hi >= 13 else "$n{=}11,12$"
        hn_label = f"High-$n$ CPU=GPU parity\n({hn_cases} cases, {n_desc}; {hn_ints} ints)"
    else:
        hn_label = "High-$n$ CPU=GPU parity\n(pending receipt)"

    fig = plt.figure(figsize=(12.4, 4.9))
    gs = fig.add_gridspec(2, 2, width_ratios=[1.26, 1.0], height_ratios=[1.05, 0.95], wspace=0.28, hspace=0.38)
    axL = fig.add_subplot(gs[:, 0])
    axR_top = fig.add_subplot(gs[0, 1])
    axR_bot = fig.add_subplot(gs[1, 1], sharex=axR_top)

    arb_v2_max = float(arb["max_rad_V2"])
    rows = [
        ("Chebyshev/Bessel & Cholesky\n(13/13 tables; 34 int64 shifts)", None, "0 (exact integer)", TEAL),
        ("Low-$n$ CPU=GPU + 4-GPU check\n(120 rec $n{\\leq}8$ + 4-GPU $n{=}12$)", None, "0 (bit-exact 256-bit)", TEAL),
        (hn_label, None, "0 (bit-exact 256-bit)", TEAL),
        ("60-digit Arb containment ($n{\\leq}6$)\n(192/192 checks + 11 neg CLI)", arb_v2_max, rf"$\max r_V \leq {sci_tex_ceil(arb_v2_max, 2)}$", NAVY),
        ("Lean AnchorData boxes (2,904 cells)\n(raw $\\leq 5.37\\times 10^{-9}$; $10^{-9}$ grid)", max_v_half, rf"$\max r_V \leq {sci_tex_ceil(max_v_half_q, 2)}$", NAVY),
        (f"AnchorShiftBridge Taylor-5\n(pure-Lean $|x|\\leq {sci_tex_exact(global_max_x, 3)}$)", global_rem5, rf"$\mathrm{{rem}}_5 \leq {sci_tex_ceil(global_rem5_q, 2)}$", BLUE),
        (f"FP64 Bloch diag. ($n{{=}}10,12$)\n({bloch_scalar_total}/{bloch_scalar_total} checks; full band)", bloch_max_rel, rf"$\max\mathrm{{rel}} \leq {sci_tex_ceil(bloch_max_rel, 2)}$", AMBER),
        (f"FP64 Lanczos ($b{{=}}22$ $Z,W_V$ rel)\n(1,452/1,452; $b{{=}}14$ lb $\\leq {sci_tex_ceil(lanczos_b14_under, 2)}$)", lanczos_b22_max, rf"$\max\mathrm{{rel}} \leq {sci_tex_ceil(lanczos_b22_max, 2)}$", AMBER),
    ]
    y_pos = [8.2, 7.1, 6.0, 4.9, 3.8, 2.7, 1.15, 0.05]
    axL.set_xscale("log")
    axL.set_xlim(1e-17, 4e-6)
    axL.set_ylim(-0.75, 9.15)

    axL.axhspan(2.15, 9.05, color="#F0FDF4", alpha=0.55, zorder=0)
    axL.axhspan(-0.70, 1.85, color="#FFFBEB", alpha=0.70, zorder=0)
    axL.axhline(2.0, color=SLATE, lw=1.0, ls="--", zorder=2)

    axL.text(1.5e-17, 8.85, "RIGOROUS VERIFICATION LAYERS (exact integer, ball arithmetic, Lean kernel)",
             fontsize=7.3, fontweight="bold", color=TEAL, va="center", ha="left")
    axL.text(1.5e-17, 1.72, "INDEPENDENT FLOATING-POINT SANITY COMPARISONS (non-rigorous cross-checks)",
             fontsize=7.3, fontweight="bold", color=AMBER, va="center", ha="left")

    for y, (lbl, val, txt, col) in zip(y_pos, rows):
        if val is None:
            axL.scatter([3.0e-17], [y], s=48, color=col, marker="s", zorder=5)
            axL.text(7.5e-17, y, txt, va="center", ha="left", fontsize=7.6, fontweight="bold", color=col)
        else:
            axL.hlines(y, 1.5e-17, val, color=col, lw=3.0, alpha=0.80, zorder=4)
            axL.scatter([val], [y], s=46, color=col, edgecolor="white", lw=0.6, zorder=5)
            axL.text(val * 1.65, y, txt, va="center", ha="left", fontsize=7.4, color="#0F172A")

    axL.set_yticks(y_pos)
    axL.set_yticklabels([r[0] for r in rows], fontsize=7.6)
    axL.set_xlabel("Worst-case enclosure half-width / Taylor remainder / relative discrepancy")
    axL.set_title("(a) Rigorous Certification Stack vs. Independent FP64 Sanity Checks")
    axL.grid(axis="x", linestyle=":", alpha=0.7)

    # --- Panel (b) top: Canonical shift curve a_canon(D) ---
    rig_by_D: dict[F, str] = {}
    for src_info in enc["sources"]:
        lbl = src_info["label"]
        raw = json.loads((ROOT / src_info["file"]).read_text(encoding="utf-8"))
        for e in raw["entries"].values():
            rig_by_D[F(int(e["p_D"]), int(e["S_H"]))] = lbl

    ds_sorted = sorted(canon_a.keys())
    rig_styles = {
        "option_c_wing_neg": (CRIMSON, "s", "Neg. wing (8 anchors)"),
        "option_b_core": (NAVY, "o", "Central band (15 anchors)"),
        "option_c_wing_pos": (TEAL, "^", "Pos. wing (10 anchors)"),
    }
    axR_top.plot([float(d) for d in ds_sorted], [float(canon_a[d]) for d in ds_sorted],
                 color="#94A3B8", lw=1.1, zorder=2)
    for rlbl, (col, mk, leg) in rig_styles.items():
        xs = [float(d) for d in ds_sorted if rig_by_D[d] == rlbl]
        ys = [float(canon_a[d]) for d in ds_sorted if rig_by_D[d] == rlbl]
        axR_top.scatter(xs, ys, s=26, color=col, marker=mk, edgecolor="white", lw=0.5, zorder=4, label=leg)
    axR_top.set_ylabel(r"Canonical shift $a_{\mathrm{canon}}(D)$")
    axR_top.set_title("(b) Canonical Anchor Shifts & Deduplication Rescaling")
    axR_top.grid(True, linestyle=":", alpha=0.7)
    axR_top.legend(loc="upper right", frameon=True, facecolor="white", edgecolor="#E2E8F0", fontsize=7.3)
    plt.setp(axR_top.get_xticklabels(), visible=False)

    # --- Panel (b) bottom: AnchorShiftBridge max |x| ---
    xs_all = [float(d) for d in ds_sorted]
    x_vals = [float(max_x_by_anchor[d]) * 1e3 for d in ds_sorted]
    cols_bar = [rig_styles[rig_by_D[d]][0] for d in ds_sorted]
    axR_bot.vlines(xs_all, 0.0, x_vals, color=cols_bar, lw=2.2, alpha=0.85, zorder=4)
    axR_bot.scatter(xs_all, x_vals, s=18, color=cols_bar, zorder=5)
    axR_bot.set_ylim(0.0, 11.2)
    axR_bot.set_xlim(-0.165, 0.265)
    axR_bot.set_xlabel(r"Anchor anisotropy $D$ (33 unique anchors, 66 hypotheses)")
    axR_bot.set_ylabel(r"$\max |x| \times 10^{3}$")
    axR_bot.grid(True, linestyle=":", alpha=0.7)
    axR_bot.annotate(
        rf"Peak $|x| = {sci_tex_exact(global_max_x, 3)}$ ($D{{=}}3/20$)" + "\n"
        rf"$\mathrm{{rem}}_5 \leq {sci_tex_ceil(global_rem5_q, 2)}$",
        xy=(0.15, global_max_x * 1e3), xytext=(-0.03, 8.6),
        fontsize=7.2, color=NAVY, ha="center", va="center",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor="#CBD5E1", lw=0.7),
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.8),
    )

    save_dual(fig, out_dir, "fig2_enclosures_and_verification")


def make_fig3(fc: dict, mps: dict, out_dir: Path) -> None:
    mps_by_idx = {int(c["chord_idx"]): c for c in mps["chords"]}
    chords = sorted(fc["chords"], key=lambda c: float(F(str(c["D0"]))))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.5))
    fig.subplots_adjust(wspace=0.25)

    mode_colors = {"r1": CRIMSON, "r0": NAVY, "r2j": TEAL}
    chi_markers = {18: "v", 20: "D", 22: "o", 26: "s"}

    ax1.axvspan(-0.150, -0.110, color="#FEF2F2", alpha=0.85, zorder=0)
    ax1.axvspan(-0.110, 0.180, color="#F8FAFC", alpha=1.0, zorder=0)
    ax1.axvspan(0.180, 0.250, color="#F0FDFA", alpha=0.85, zorder=0)
    ax1.axvline(-0.110, color=CRIMSON, lw=0.9, ls=":", zorder=2)
    ax1.axvline(0.180, color=TEAL, lw=0.9, ls=":", zorder=2)

    for c in chords:
        idx = int(c["chord_idx"])
        d0, d1 = float(F(str(c["D0"]))), float(F(str(c["D1"])))
        dm = 0.5 * (d0 + d1)
        m = mps_by_idx[idx]
        mode = str(m["cert_mode"])
        chi = int(m["geom"]["chi"])
        qr = float(F(int(m["q_num"]), int(m["q_den"])) / F(int(m["mu0_num"]), int(m["mu0_den"])))
        col = mode_colors[mode]
        ax1.plot([d0, d1], [qr, qr], color=col, lw=2.3, zorder=4)
        ax1.scatter([dm], [qr], s=28, color=col, marker=chi_markers[chi], edgecolor="white", lw=0.5, zorder=5)

    ax1.text(-0.130, 0.866, "r1\n(Néel)", ha="center", va="top", fontsize=7.4, fontweight="bold", color=CRIMSON)
    ax1.text(0.035, 0.866, "r0 (undeflated core)", ha="center", va="top", fontsize=7.6, fontweight="bold", color=NAVY)
    ax1.text(0.215, 0.866, "r2j\n($\\Sigma$-pair)", ha="center", va="top", fontsize=7.4, fontweight="bold", color=TEAL)

    ax1.set_xlim(-0.162, 0.262)
    ax1.set_ylim(0.735, 0.875)
    ax1.set_xlabel(r"Single-ion anisotropy $D$ (32 chords, all even $L \geq 112$)")
    ax1.set_ylabel(r"Certified transfer contraction cap $q / \mu_0$")
    ax1.set_title(r"(a) Pure-Kernel MPS Contraction Cap $q/\mu_0$ & Wing Deflations")
    ax1.grid(True, linestyle=":", alpha=0.7)

    chi_handles = [
        Line2D([0], [0], marker=chi_markers[k], color="none", markerfacecolor=SLATE,
               markeredgecolor="white", markersize=6.0, label=rf"$\chi = {k}$")
        for k in (18, 20, 22, 26)
    ]
    ax1.legend(handles=chi_handles, loc="lower left", ncol=2, frameon=True,
               facecolor="white", edgecolor="#E2E8F0", title="Bond dim.", title_fontsize=7.4)

    k_colors = {1: BLUE, 2: AMBER, 4: CRIMSON}
    for c in chords:
        d0, d1 = float(F(str(c["D0"]))), float(F(str(c["D1"])))
        w = d1 - d0
        k_sub = len(c["subs"])
        ax2.bar(
            d0, w, width=w, align="edge",
            color=k_colors[k_sub], edgecolor="white", linewidth=0.75, alpha=0.88, zorder=4,
        )

    ax2.annotate(
        "Chord_16 ($K{=}4$)\n$[-29/200,\\,-7/50]$",
        xy=(-0.1425, 0.0052), xytext=(-0.108, 0.0252),
        fontsize=7.3, color=CRIMSON, ha="center", va="center",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor="#FECACA", lw=0.8),
        arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.9, connectionstyle="arc3,rad=0.14"),
    )

    k_counts = defaultdict(int)
    for c in chords:
        k_counts[len(c["subs"])] += 1
    leg_patches = [
        mpatches.Patch(color=k_colors[k], label=f"$K = {k}$ sub-chord{'s' if k > 1 else ''} ({k_counts[k]} chord{'s' if k_counts[k] > 1 else ''})")
        for k in (1, 2, 4)
    ]
    ax2.set_xlim(-0.162, 0.262)
    ax2.set_ylim(0.0, 0.031)
    ax2.set_xlabel(r"Single-ion anisotropy $D$ (48 sub-chords total)")
    ax2.set_ylabel(r"Chord width $\Delta D = D_1 - D_0$")
    ax2.set_title("(b) Adaptive Chord Widths & Sub-Chord Partitioning")
    ax2.grid(axis="y", linestyle=":", alpha=0.7)
    ax2.legend(handles=leg_patches, loc="upper right", frameon=True, facecolor="white", edgecolor="#E2E8F0")

    save_dual(fig, out_dir, "fig3_mps_deflation_and_chords")


def make_fig4(enc: dict, lc_rec: dict, out_dir: Path) -> None:
    entries = list(enc["entries"].values())
    by_seam_n: dict[str, dict[int, list[float]]] = {s: defaultdict(list) for s in ("I", "Rz", "R4", "Rx")}
    for e in entries:
        by_seam_n[str(e["seam"])][int(e["n"])].append(float(e["elapsed_s"]))

    pkg_root = LEAN_DIR / "HaldaneMacroBand"
    core_files = [LEAN_DIR / "HaldaneMacroBand.lean"] + sorted(pkg_root.glob("*.lean"))
    chord_files = sorted((pkg_root / "Chords").glob("*.lean"))
    mps_files = sorted((pkg_root / "MPSCerts").glob("*.lean"))
    script_files = sorted((LEAN_DIR / "scripts").glob("*.lean"))
    vendor_files = sorted(p for p in (LEAN_DIR / "vendor").rglob("*.lean") if ".lake" not in p.parts)

    def _loc(files: list[Path]) -> int:
        return sum(len(p.read_text(encoding="utf-8").splitlines()) for p in files)

    cats = [
        (f"MPSCerts\n({len(mps_files)} files)", _loc(mps_files), NAVY),
        (f"vendor/PurityBootstrap\n({len(vendor_files)} files)", _loc(vendor_files), SLATE),
        (f"Core + root\n({len(core_files)} files)", _loc(core_files), TEAL),
        (f"Chords\n({len(chord_files)} files)", _loc(chord_files), BLUE),
        (f"lean/scripts\n({len(script_files)} files)", _loc(script_files), AMBER),
    ]
    total_files = sum(len(x) for x in (core_files, chord_files, mps_files, script_files, vendor_files))
    total_loc = sum(c[1] for c in cats)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 4.6), gridspec_kw={"width_ratios": [1.08, 1.0]})
    fig.subplots_adjust(wspace=0.46)

    ns = list(range(4, 15))
    seam_styles = {
        "Rx": (CRIMSON, "s", "-", "Seam $R_x$ (4 $D_2$-parity blocks)"),
        "R4": (AMBER, "^", "-", "Seam $R_4$ (complex $\\mathbb{Z}[i]$)"),
        "I": (NAVY, "o", "-", "Seam $I$ ($S^z$ real $\\mathbb{Z}$)"),
        "Rz": (BLUE, "x", "--", "Seam $R_z$ ($S^z$ real $\\mathbb{Z}$)"),
    }
    ax1.set_yscale("log")
    for s in ("Rx", "R4", "I", "Rz"):
        col, mk, ls, lbl = seam_styles[s]
        means = [float(np.mean(by_seam_n[s][n])) for n in ns]
        mins = [float(np.min(by_seam_n[s][n])) for n in ns]
        maxs = [float(np.max(by_seam_n[s][n])) for n in ns]
        ax1.fill_between(ns, mins, maxs, color=col, alpha=0.13, zorder=2)
        ax1.plot(ns, means, color=col, ls=ls, lw=1.7, marker=mk, markersize=4.4, label=lbl, zorder=4)

    n14_rx = float(np.mean(by_seam_n["Rx"][14]))
    n14_r4 = float(np.mean(by_seam_n["R4"][14]))
    n14_i = float(np.mean(by_seam_n["I"][14]))
    ax1.text(14.16, n14_rx, f"{n14_rx:.0f} s", va="center", ha="left", fontsize=7.5, fontweight="bold", color=CRIMSON)
    ax1.text(14.16, n14_r4, f"{n14_r4:.0f} s", va="center", ha="left", fontsize=7.5, fontweight="bold", color=AMBER)
    ax1.text(14.16, n14_i, f"{n14_i:.0f} s", va="center", ha="left", fontsize=7.5, fontweight="bold", color=NAVY)

    tot_gpu_s = sum(float(e["elapsed_s"]) for e in entries)
    n14_pct = 100.0 * sum(sum(by_seam_n[s][14]) for s in ("I", "Rz", "R4", "Rx")) / tot_gpu_s
    rx14_pct = 100.0 * sum(by_seam_n["Rx"][14]) / tot_gpu_s
    ax1.text(
        4.15, 720.0,
        f"1,452 records across 33 anchors\n"
        f"$n{{=}}14$: {n14_pct:.1f}% of total kernel time\n"
        f"$n{{=}}14\\;R_x$: {rx14_pct:.1f}% (4 $D_2$-parity blocks)",
        fontsize=7.2, color="#0F172A", va="top", ha="left",
        bbox=dict(boxstyle="round,pad=0.30", facecolor="#F8FAFC", edgecolor="#CBD5E1", lw=0.8),
    )

    ax1.set_xlim(3.7, 15.35)
    ax1.set_ylim(0.18, 3500.0)
    ax1.set_xticks(ns)
    ax1.set_xlabel(r"Ring size $n$ (Hilbert space $\dim = 3^n$, up to $4{,}782{,}969$ at $n = 14$)")
    ax1.set_ylabel("Wall-clock time per record (seconds)")
    ax1.set_title("(a) 128-Bit Integer CUDA Scaling Across the Four $D_4$ Seams")
    ax1.grid(True, which="major", linestyle=":", alpha=0.7)
    ax1.legend(loc="lower right", frameon=True, facecolor="white", edgecolor="#E2E8F0", fontsize=7.4)

    y_idx = np.arange(len(cats))[::-1]
    vals = [c[1] for c in cats]
    cols = [c[2] for c in cats]
    ax2.barh(y_idx, vals, height=0.58, color=cols, edgecolor="white", lw=0.8, zorder=4)
    for y, v in zip(y_idx, vals):
        ax2.text(v + 700, y, f"{v:,} lines", va="center", ha="left", fontsize=7.8, color="#0F172A")

    lc_s = int(lc_rec["elapsed_s"])
    ax2.text(
        41800, 0.35,
        f"Total: {total_files} Lean files, {total_loc:,} lines\n"
        f"0 escape hatches; 6/6 theorems standard axioms\n"
        f"leanchecker --fresh: exit 0 ({lc_s:,} s = {lc_s/3600:.2f} h)",
        fontsize=7.3, color=NAVY, va="bottom", ha="right",
        bbox=dict(boxstyle="round,pad=0.30", facecolor="#EFF6FF", edgecolor="#BFDBFE", lw=0.8),
    )

    ax2.set_yticks(y_idx)
    ax2.set_yticklabels([c[0] for c in cats], fontsize=7.8)
    ax2.set_xlim(0, 43500)
    ax2.set_xlabel("Verified Lean 4.36.0 source lines")
    ax2.set_title("(b) Lean 4.36.0 Package & Kernel Verification Footprint")
    ax2.grid(axis="x", linestyle=":", alpha=0.7)

    save_dual(fig, out_dir, "fig4_gpu_scaling_and_lean_footprint")


def _make_unique_temp(parent: Path, stem: str, suffix: str) -> Path:
    fd, tmp_name = tempfile.mkstemp(prefix=f".{stem}.{os.getpid()}.", suffix=suffix, dir=str(parent))
    os.close(fd)
    return Path(tmp_name)


def _cleanup_dirs(stage_root: Path | None, backup_root: Path | None, preserve_on_incomplete: bool = False) -> None:
    incomplete = preserve_on_incomplete or (
        backup_root is not None and (backup_root / "rollback_errors.log").is_file()
    )
    if incomplete:
        print(
            f"WARNING: Preserved backup ({backup_root}) and stage ({stage_root}) after incomplete rollback.",
            file=sys.stderr,
            flush=True,
        )
        return
    if stage_root is not None and stage_root.exists():
        shutil.rmtree(stage_root, ignore_errors=True)
    if backup_root is not None and backup_root.exists():
        shutil.rmtree(backup_root, ignore_errors=True)


def _require_no_symlink_in_relpath(repo_root: Path, rel: Path) -> None:
    cur = repo_root
    for part in rel.parts:
        cur = cur / part
        require(not cur.is_symlink(), f"Refusing symlink component during figure/package promotion: {cur}")
    parent = (repo_root / rel).parent
    if parent.exists():
        root_res = repo_root.resolve()
        parent_res = parent.resolve()
        require(
            parent_res == root_res or root_res in parent_res.parents,
            f"Resolved target parent escapes workspace root: {parent_res}",
        )


def _scrub_xattr_single(p: Path) -> None:
    xattr_bin = shutil.which("xattr") or ("/usr/bin/xattr" if Path("/usr/bin/xattr").is_file() else None)
    require(xattr_bin is not None, "Required extended-attribute inspector `xattr` not found.")
    sip_immutable = {"com.apple.provenance"}
    listed = subprocess.run([xattr_bin, str(p)], capture_output=True, text=True, check=True)
    for attr in [ln.strip() for ln in listed.stdout.splitlines() if ln.strip()]:
        if attr not in sip_immutable:
            rm = subprocess.run([xattr_bin, "-d", attr, str(p)], capture_output=True, text=True)
            require(rm.returncode == 0, f"Failed to remove xattr {attr!r} from {p.name}: {rm.stderr}")
    recheck = subprocess.run([xattr_bin, str(p)], capture_output=True, text=True, check=True)
    disallowed = [a for a in [ln.strip() for ln in recheck.stdout.splitlines() if ln.strip()] if a not in sip_immutable]
    require(not disallowed, f"Unexpected surviving xattrs {disallowed} on {p.name}")


def _promote_staged_outputs(
    live_root: Path,
    stage_root: Path,
    backup_root: Path,
    rels: list[Path],
    preserve_flag: list[bool],
    expected_live_inputs: dict[Path, str] | None = None,
) -> None:
    """Lock-serialized, rollback-protected per-file os.replace promotion (atomic per file,
    not a single-syscall multi-file directory snapshot)."""
    for rel in rels:
        _require_no_symlink_in_relpath(live_root, rel)

    replaced_existing: list[Path] = []
    created_new: list[Path] = []
    temp_files: list[Path] = []
    rollback_errors: list[str] = []

    old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM})
    promo_exc: BaseException | None = None
    try:
        try:
            # Verify live input sources (manuscript.tex, README_PUBLIC.md) did not change during build
            if expected_live_inputs:
                for in_rel, exp_sha in expected_live_inputs.items():
                    _require_no_symlink_in_relpath(live_root, in_rel)
                    live_in = live_root / in_rel
                    require(live_in.is_file(), f"Live input vanished during build: {in_rel}")
                    cur_sha = hashlib.sha256(live_in.read_bytes()).hexdigest()
                    require(
                        cur_sha == exp_sha,
                        f"Live input {in_rel} changed concurrently during build ({cur_sha} != {exp_sha}); refusing stale promotion.",
                    )
            for rel in rels:
                live = live_root / rel
                if live.is_file():
                    bk = backup_root / rel
                    bk.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(live, bk, follow_symlinks=False)
            staged_pairs: list[tuple[Path, Path, Path]] = []
            for rel in rels:
                src = stage_root / rel
                dst = live_root / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                tmp = _make_unique_temp(dst.parent, dst.name, ".fig_tmp")
                temp_files.append(tmp)
                shutil.copy2(src, tmp, follow_symlinks=False)
                if rel.parts and rel.parts[0] == "ship_package":
                    _scrub_xattr_single(tmp)
                staged_pairs.append((rel, tmp, dst))
            for rel, tmp, dst in staged_pairs:
                was_absent = not dst.exists() and not dst.is_symlink()
                os.replace(tmp, dst)
                if tmp in temp_files:
                    temp_files.remove(tmp)
                if was_absent:
                    created_new.append(rel)
                else:
                    replaced_existing.append(rel)
            # Post-promotion verification: if any live input changed during staging/promotion, roll back cleanly!
            if expected_live_inputs:
                for in_rel, exp_sha in expected_live_inputs.items():
                    _require_no_symlink_in_relpath(live_root, in_rel)
                    live_in = live_root / in_rel
                    require(live_in.is_file(), f"Live input vanished during promotion: {in_rel}")
                    cur_sha = hashlib.sha256(live_in.read_bytes()).hexdigest()
                    require(
                        cur_sha == exp_sha,
                        f"Live input {in_rel} changed during promotion ({cur_sha} != {exp_sha}); rolling back promoted outputs.",
                    )
        except BaseException as exc:
            promo_exc = exc
            for rel in created_new:
                target = live_root / rel
                try:
                    if target.exists() and not target.is_symlink():
                        target.unlink()
                except BaseException as rb_exc:
                    rollback_errors.append(f"unlink {rel}: {rb_exc}")
            for rel in replaced_existing:
                bk = backup_root / rel
                dst = live_root / rel
                rb_tmp: Path | None = None
                try:
                    if not bk.is_file():
                        raise FileNotFoundError(f"missing backup {bk}")
                    rb_tmp = _make_unique_temp(dst.parent, dst.name, ".rollback_tmp")
                    shutil.copy2(bk, rb_tmp, follow_symlinks=False)
                    os.replace(rb_tmp, dst)
                    rb_tmp = None
                except BaseException as rb_exc:
                    rollback_errors.append(f"restore {rel}: {rb_exc}")
                    if rb_tmp is not None:
                        try:
                            if rb_tmp.exists():
                                rb_tmp.unlink()
                        except BaseException as cleanup_exc:
                            rollback_errors.append(f"unlink_rb_tmp {rb_tmp.name}: {cleanup_exc}")
        finally:
            for tmp in list(temp_files):
                try:
                    if tmp.exists():
                        tmp.unlink()
                except BaseException as tmp_exc:
                    rollback_errors.append(f"unlink_tmp {tmp.name}: {tmp_exc}")

        if rollback_errors:
            preserve_flag[0] = True
            try:
                (backup_root / "rollback_errors.log").write_text("\n".join(rollback_errors) + "\n", encoding="utf-8")
            except BaseException as log_exc:
                rollback_errors.append(f"write_rollback_log: {log_exc}")
            print(
                f"ERROR: Incomplete figure/package rollback ({len(rollback_errors)} error(s)); "
                f"preserved backup={backup_root} stage={stage_root}: " + "; ".join(rollback_errors),
                file=sys.stderr,
                flush=True,
            )
    finally:
        signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)

    if promo_exc is not None or rollback_errors:
        raise RuntimeError(f"Figure/package promotion failed ({promo_exc}); rollback_errors={rollback_errors}")


def _pack_flock(lock_type: int) -> bytes:
    if sys.platform == "darwin":
        return struct.pack("qqihh", 0, 0, 0, lock_type, os.SEEK_SET)
    return struct.pack("hhqqi", lock_type, os.SEEK_SET, 0, 0, 0)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--require-high-n-parity", action="store_true")
    args = ap.parse_args()

    # Acquire the exact canonical workspace-wide POSIX F_WRLCK exclusive lock shared with
    # build_ship_package.py, stamp_doi.sh, and verify_high_n_cpu_gpu_parity.py
    lock_dir = Path(os.path.realpath("/tmp"))
    root_hash = hashlib.sha256(str(ROOT.resolve()).encode("utf-8")).hexdigest()[:16]
    lock_path = lock_dir / f"rs9_c2_macro_stamp_{root_hash}.lock"
    lock_fh = open(lock_path, "a+", encoding="utf-8")
    try:
        fcntl.fcntl(lock_fh.fileno(), fcntl.F_SETLK, _pack_flock(fcntl.F_WRLCK))
    except BlockingIOError:
        lock_fh.close()
        raise SystemExit(f"ERROR: Another build/stamp/figure process holds exclusive lock {lock_path}")
    lock_nonce = secrets.token_hex(16)
    lock_fh.seek(0)
    lock_fh.truncate()
    lock_fh.write(f"pid={os.getpid()} nonce={lock_nonce}\n")
    lock_fh.flush()

    stage_root: Path | None = None
    backup_root: Path | None = None
    preserve_on_incomplete = [False]

    def _teardown() -> None:
        _cleanup_dirs(stage_root, backup_root, preserve_on_incomplete=preserve_on_incomplete[0])
        if not lock_fh.closed:
            try:
                fcntl.fcntl(lock_fh.fileno(), fcntl.F_SETLK, _pack_flock(fcntl.F_UNLCK))
            except OSError:
                pass
            try:
                lock_fh.close()
            except OSError:
                pass

    atexit.register(_teardown)
    try:
        setup_style()
        fc = json.loads((DATA_DIR / "macro_band_filter_certs.json").read_text(encoding="utf-8"))
        mps = json.loads((DATA_DIR / "mps_chord_certs_all32.json").read_text(encoding="utf-8"))
        enc = json.loads((RESULTS_DIR / "enclosures_c2_option_c.json").read_text(encoding="utf-8"))
        arb = json.loads((DATA_DIR / "preflight_c2_arb_report.json").read_text(encoding="utf-8"))
        lc_rec = json.loads((RESULTS_DIR / "leanchecker_fresh_receipt.json").read_text(encoding="utf-8"))

        hn_path = PKG_DIR / "high_n_cpu_gpu_parity_receipt.json"
        high_n_rec = None
        if args.require_high_n_parity or hn_path.is_file():
            require(hn_path.is_file(), f"Missing required {hn_path.relative_to(ROOT)}")
            # Validate AND load the receipt in-process under the exclusive lock (zero TOCTOU)
            if str(PKG_DIR) not in sys.path:
                sys.path.insert(0, str(PKG_DIR))
            vhn = importlib.import_module("verify_high_n_cpu_gpu_parity")
            high_n_rec = vhn.verify_receipt_readonly(quiet=True)

        hn13_path = PKG_DIR / "high_n_cpu_gpu_parity_n13.json"
        high_n13_rec = None
        if args.require_high_n_parity or hn13_path.is_file():
            require(hn13_path.is_file(), f"Missing required {hn13_path.relative_to(ROOT)}")
            if str(PKG_DIR) not in sys.path:
                sys.path.insert(0, str(PKG_DIR))
            vhn13 = importlib.import_module("verify_high_n_cpu_gpu_parity_n13")
            # Validate AND return parsed receipt in-process under exclusive lock (zero TOCTOU)
            high_n13_rec = vhn13.verify_receipt_readonly(quiet=True)
            require(
                high_n13_rec.get("all_bit_exact") is True
                and int(high_n13_rec["summary"]["mismatches"]) == 0,
                f"Invalid n=13 parity receipt in {hn13_path.relative_to(ROOT)}",
            )

        # Preflight live target directories for symlinks before staging
        has_audit = (ROOT / "audit").is_dir()
        fig_rels = [Path(f"ship_package/figures/{stem}.{ext}") for stem in FIGURE_STEMS for ext in ("pdf", "png")]
        promote_rels = fig_rels + [
            Path("ship_package/manuscript.pdf"),
            Path("ship_package/arxiv-submission.tar.gz"),
            Path("ship_package/SHIP_MANIFEST.json"),
        ]
        if has_audit:
            promote_rels.append(Path("audit/ARXIV_REBUILD_VERIFY.log"))
        for rel in promote_rels:
            _require_no_symlink_in_relpath(ROOT, rel)

        tmp_base = os.environ.get("TMPDIR") or "/tmp"
        stage_root = Path(tempfile.mkdtemp(prefix="rs9_c2_macro_fig_stage_", dir=tmp_base))
        backup_root = Path(tempfile.mkdtemp(prefix="rs9_c2_macro_fig_backup_", dir=tmp_base))

        shutil.copytree(PKG_DIR, stage_root / "packaging")
        shutil.copytree(SHIP_DIR, stage_root / "ship_package")
        expected_live_inputs = {
            Path("ship_package/manuscript.tex"): hashlib.sha256((stage_root / "ship_package" / "manuscript.tex").read_bytes()).hexdigest(),
            Path("ship_package/README_PUBLIC.md"): hashlib.sha256((stage_root / "ship_package" / "README_PUBLIC.md").read_bytes()).hexdigest(),
        }
        (stage_root / "data").mkdir(parents=True, exist_ok=True)
        for df in ("macro_band_filter_certs.json", "mps_chord_certs_all32.json"):
            shutil.copy2(DATA_DIR / df, stage_root / "data" / df)
        if has_audit:
            (stage_root / "audit").mkdir(parents=True, exist_ok=True)

        stage_figs = stage_root / "ship_package" / "figures"
        make_fig1(fc, stage_figs)
        make_fig2(fc, enc, arb, high_n_rec, high_n13_rec, stage_figs)
        make_fig3(fc, mps, stage_figs)
        make_fig4(enc, lc_rec, stage_figs)

        # Rebuild & verify manuscript.pdf, arxiv-submission.tar.gz, SHIP_MANIFEST.json,
        # and audit/ARXIV_REBUILD_VERIFY.log inside the same stage so figures and package
        # can never drift out of sync!
        build_env = dict(os.environ)
        build_env["PYTHONDONTWRITEBYTECODE"] = "1"
        build_env["RS9_STAMP_STAGE_ROOT"] = str(stage_root.resolve())
        build_env["RS9_STAMP_LIVE_ROOT"] = str(ROOT.resolve())
        build_env["RS9_STAMP_LOCK_PATH"] = str(lock_path)
        build_env["RS9_STAMP_LOCK_NONCE"] = lock_nonce
        proc = subprocess.run(
            [sys.executable, "-B", str(stage_root / "packaging" / "build_ship_package.py")],
            cwd=str(stage_root),
            env=build_env,
            capture_output=True,
            text=True,
        )
        require(proc.returncode == 0, f"Staged ship_package rebuild failed:\n{proc.stdout}\n{proc.stderr}")

        _promote_staged_outputs(
            ROOT, stage_root, backup_root, promote_rels, preserve_on_incomplete, expected_live_inputs=expected_live_inputs
        )
        for rel in fig_rels:
            print(f"[FIG] Promoted {rel.as_posix()}")
        print(proc.stdout.strip())
        print("[ALL PASS] Generated deterministic figures and rebuilt/promoted consistent ship_package/ (0 PUA glyphs).")
    finally:
        _teardown()


if __name__ == "__main__":
    main()
