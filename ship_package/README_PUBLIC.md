# Conditional Lean 4 Certification of a Macroscopic Uniform Finite-Volume Haldane Spectral-Gap Band

**Author:** Dale Richards-Smith, RS9 Systems (`rs9.com.au`, `lab@rs9.com.au`)  
**Date:** December 4, 2026  
**Subjects:** Mathematical Physics (`math-ph`); Strongly Correlated Electrons (`cond-mat.str-el`)  
**Release Status:** Final DOI-stamped release `v1.1.0` (`10.5281/zenodo.24793405`)
**Archival DOI:** `10.5281/zenodo.24793405` (Concept DOI: `10.5281/zenodo.24784703`)

## Overview

This release package contains the publication manuscript (`manuscript.tex`, `manuscript.pdf`), four pure-vector figures (`figures/`), a deterministic POSIX `ustar` arXiv submission bundle (`arxiv-submission.tar.gz`), and a strict SHA-256 manifest (`SHIP_MANIFEST.json`) for the Lean 4.36.0 formalization **`HaldaneMacroBand`**.

**Headline theorem (`HaldaneMacroBand.MacroBandTheorem.haldane_option_c_macro_band_gap_896` & `_charpoly`):** Conditional solely on the explicitly typed external enclosure hypothesis `MacroBandEnclosures` (66 canonical anchor-temperature tables across 33 unique anchors, zero custom axioms, zero external variational oracle), the periodic spin-1 Heisenberg chain with uniaxial single-ion anisotropy $H_L(D) = \sum_{j=1}^L (\mathbf{S}_j \cdot \mathbf{S}_{j+1} + D (S_j^z)^2)$ has a unique finite-volume ground state and a uniform spectral gap
$$\gamma_L(D) > \frac{\log 20}{352} > 0.00851$$
for every real $D \in [-3/20, +1/4]$ ($\Delta D = 0.400$) and every even periodic length $L \ge 896$, alongside nested sub-band theorems on $[-1/20, +1/20]$ and $[-1/10, +3/20]$. No infinite-volume ground state is constructed; the theorem yields the uniform finite-volume gap and $\liminf_{\text{even } L \to \infty} \gamma_L(D) \ge \log(20)/352$.

## Two-Layer Verification Architecture

1. **Pure Lean 4.36.0 proof kernel (`lean/HaldaneMacroBand`, 114 Lean files, 82,360 lines):**
   - Free of `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `@[extern]`, and `partial def`.
   - All 6 exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (`lean/scripts/audit_axioms.lean`) and match concrete `H_spin1` signatures (`lean/scripts/replay_root.lean`).
   - Standalone `lake env leanchecker --fresh HaldaneMacroBand` exited `0` in `9,238 s` (`2.57 h`; cryptographically bound to live `.olean` SHA-256 digests in `results/leanchecker_fresh_receipt.json`).
   - Covers axial $D_4$ 4-seam reduction (with $O(2)$ pairing of $B_1, B_2$ via $R_z(\pi/4)$ and $E_+, E_-$ via $R_z(\pi/2)$), transcendental-free Peierls--Bogoliubov convexity (`ConvexTLC.lean`), degree-14 one-sided affine filters across 32 chords (48 sub-chords, all closing in 4 rounds with $\max p_4 = 9.1824 \times 10^{-3} \le 0.01$), canonical one-per-anchor shift rescaling (`AnchorShiftBridge`, $|x| \le 539/62500 = 8.624 \times 10^{-3}$, Taylor-5 remainder $\le 6.67 \times 10^{-16}$), and all 32 pure-kernel all-even ($L \ge 112$) variational MPS certificates (`WSymmChordCert0` / `r0`, `WSymmChordCert1` / `r1`, `WSymmChordCert2J` / `r2j`, $\chi \in \{18, 20, 22, 26\}$).

2. **External 128-bit integer GPU enclosures (`MacroBandEnclosures`, 1,452 records across 33 anchors, $n = 4\dots 14$, $b \in \{14, 22\}$, 82,652 s total kernel compute on 4x RTX 5090 hardware):**
   - **Rigorous verification layers:** 13/13 Chebyshev/Bessel tables verified in exact arbitrary-precision Python integer arithmetic (192-bit internal scaling, 128-bit output scale) + 34-entry exact `int64` Cholesky open-chain shift archive (all 33 production anchors plus unused pre-certified midpoint $D = 9/40$); 48 distinct / 192 scalar 60-digit Arb ball containments ($n \le 6$, upward-rounded worst radii $r_{Z,22} \le 8.08\times 10^{-11}$, $r_{V,22} \le 4.85\times 10^{-10}$) + 11/11 negative CLI rejections; 120/120 low-$n$ ($n \le 8$) + 30/30 $n = 11, 12$ (`1,644.68 s` local CPU; `packaging/verify_high_n_cpu_gpu_parity.py`) + 3/3 $n = 13$ (`3^13 = 1,594,323` states across all three datasets at $D \in \{-3/20, 0, +1/4\}$, `9,677.00 s` local CPU; `packaging/verify_high_n_cpu_gpu_parity_n13.py`) bit-exact 256-bit CPU=GPU parity (33 high-$n$ cases / 132 exact integers, 0 mismatches) + 4-GPU $n=12$ cross-device check at $D = -3/20$, seam $I$.
   - **Independent floating-point sanity comparisons:** 56 distinct / 112 scalar zero-shared-code FP64 Bloch diagonalizations ($n = 10, 12$, worst relative difference $5.83 \times 10^{-12}$) and 1,452/1,452 FP64 Lanczos spectrum comparisons ($b = 22$ max relative difference $5.04 \times 10^{-10}$; $b = 14$ max underflow $7.94 \times 10^{-14}$).

## Reproducing Verification & Ship Package

From the repository root (note that the public Zenodo deposit requires a dedicated release-screening export rather than copying an unscreened working tree directly, and omits local `.lake/` build outputs and internal logs):

```bash
# 1. From a fresh source-only extraction (no pre-built .lake/ cache):
#    First build Lean 4.36.0 and replay the axiom audit, root signatures, and standalone kernel checker (~2.6h)
(cd lean && lake build HaldaneMacroBand \
  && lake env lean scripts/audit_axioms.lean \
  && lake env lean scripts/replay_root.lean \
  && lake env leanchecker --fresh HaldaneMacroBand)

# 2. On an already-built workspace whose .olean files match results/leanchecker_fresh_receipt.json:
#    Full 7-gate read-only pure-stdlib audit (runs lake build --no-build + live 2.57h leanchecker --fresh)
./verify_all.sh

#    Fast 7-gate read-only audit (runs lake build --no-build + cryptographic .olean receipt binding)
./verify_all.sh --fast-lean

# 3. Read-only checks of the standalone high-n (n = 11, 12, 13) bit-exact CPU=GPU parity receipts
python3 -B packaging/verify_high_n_cpu_gpu_parity.py --check
python3 -B packaging/verify_high_n_cpu_gpu_parity_n13.py --check

# 4. Regenerate deterministic figures AND rebuild/verify the entire ship_package/
#    in one lock-serialized staged transaction (0 TeX warnings, 0 PUA glyphs, bit-identical PDF rebuild)
python3 -O -B packaging/generate_figures.py --require-high-n-parity

# 5. Rebuild/verify ship_package/ alone when only manuscript.tex or README_PUBLIC.md changed
python3 -B packaging/build_ship_package.py
```

## Ship Package Contents (`SHIP_MANIFEST.json`)

- `manuscript.tex` & `manuscript.pdf` — Publication LaTeX source and compiled PDF (`0` TeX warnings, `0` PUA glyphs).
- `arxiv-submission.tar.gz` — Deterministic POSIX `ustar` arXiv upload bundle (`manuscript.tex` + 4 vector PDF figures, verified clean unpack & recompile).
- `figures/fig1_macro_band_and_defects.{pdf,png}` — Certified band in the $(J{=}1, D)$ phase diagram & 4-round bootstrap defects across all 32 chords.
- `figures/fig2_enclosures_and_verification.{pdf,png}` — Rigorous vs.\ FP64 verification hierarchy & canonical anchor-shift rescaling.
- `figures/fig3_mps_deflation_and_chords.{pdf,png}` — Pure-kernel MPS contraction caps ($q/\mu_0$, `r1`/`r0`/`r2j`) & adaptive chord widths / sub-chords.
- `figures/fig4_gpu_scaling_and_lean_footprint.{pdf,png}` — Per-seam 128-bit CUDA runtime scaling ($n=4\dots 14$) & Lean 4.36.0 modular proof footprint.
- `README_PUBLIC.md` & `SHIP_MANIFEST.json` — Public guide and exact SHA-256 / byte-length inventory.

## AI-Tooling Disclosure

Generative AI tools assisted with developing the Lean formalization, reviewing the implementation, and drafting and revising the manuscript. All mathematical claims and numerical checks rest strictly on reproducible mechanical verification (`leanchecker --fresh`, standalone exact-rational replay, 60-digit Arb containment, bit-exact CPU/GPU parity, and independent cross-checks).
