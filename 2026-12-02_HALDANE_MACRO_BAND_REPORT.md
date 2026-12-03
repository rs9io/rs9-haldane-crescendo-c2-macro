# Machine-Checked Proof of an Unbroken Macroscopic Haldane Spectral-Gap Band for the Spin-1 Anisotropic Heisenberg Chain (`D ∈ [-3/20, +1/4]`)

**Conditional on Externally Supported Thermal-Trace Anchor Enclosures (`MacroBandEnclosures`)**

**Author:** Dale Richards-Smith, RS9 Systems (`rs9.com.au`, `lab@rs9.com.au`)  
**Date:** 3 December 2026  
**Lean Package:** `HaldaneMacroBand` (Lean 4.36.0, `0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`)

---

## 1. Executive Summary

We construct a Lean 4.36.0 machine-checked proof establishing that, conditional on a single canonical bundle `enc : MacroBandEnclosures` of 33 externally computed thermal-trace anchor enclosures, the periodic spin-1 antiferromagnetic Heisenberg chain with single-ion anisotropy,
$$H_L(D) = \sum_{i=0}^{L-1} \left(\mathbf{S}_i \cdot \mathbf{S}_{i+1} + D (S_i^z)^2\right),$$
possesses a unique ground state and a **uniform spectral gap $\gamma_L > \frac{\ln 20}{352} \approx 0.0085106$ for every even ring length $L \ge 896$** across the entire unbroken real interval
$$D \in \left[-\frac{3}{20},\, +\frac{1}{4}\right] = [-0.150,\, +0.250].$$

All **32 consecutive chords** (`Chord_00` through `Chord_31`, partitioned into 48 exact rational sub-chords over **33 unique GPU anchors**) close in **4 bootstrap rounds** under uniform inverse temperatures $b \in \{14, 22\}$. Every variational matrix-product-state (MPS) energy upper bound, $D_4$ symmetry reduction, log-partition convexity argument, anchor shift bridge, continuous-interval transfer-matrix filter, and characteristic-polynomial multiplicity lift is proved **unconditionally inside the Lean 4.36.0 kernel** with zero external variational, symmetry, convexity, or filter oracles.

### Prior-Art Context

- **Single connected macroscopic interval vs. prior periodic criteria:** The certified band width $\Delta D = 0.400$ is **$40{,}000{,}000\times$ wider** than Tasaki's analytic periodic perturbation criterion $|D| \le 5 \times 10^{-9}$ (width $10^{-8}$, `arXiv:2610.34330v2`, §4.6 and Appendix A; Tasaki also establishes related infinite-chain gap results via different methods).
- **Pointwise and local periodic proofs:** Prior computer-assisted periodic proofs established the spectral gap at isolated points or narrow local neighborhoods, including the September 2026 periodic spin-one Haldane gap preprint at $D = 0$ (OpenAI Math, *The periodic spin-one Haldane gap*, September 2026), Lu's stronger isotropic $D = 0$ spectral gap lower bound (`arXiv:2611.11049`), and earlier RS9 periodic intervals around $D = 1/4$ (`Richards-Smith, arXiv:2611.39275`, §5, which extend slightly beyond $+0.250$ locally).
- **Advance delivered here:** A **single unbroken connected macroscopic interval** $[-3/20, +1/4]$ spanning from the Néel-adjacent negative-anisotropy regime across the isotropic 1983 Haldane point $D = 0$ to the large-$D$-adjacent positive-anisotropy regime, governed by a **single common finite-ring bound ($L \ge 896$, $\gamma_L > \ln(20)/352$)** and backed by **100% pure-kernel variational MPS certificates** across all 32 chords.

### Exported Machine-Checked Theorems (`HaldaneMacroBand.MacroBandTheorem`)

| Theorem (both eigenvalue and `_charpoly` forms) | Continuous Interval in $D \in \mathbb{R}$ | Width $\Delta D$ | Unique Anchors | Chords | Even Ring Length | Uniform Spectral Gap Lower Bound |
|---|---|---:|---:|---:|---:|---:|
| `haldane_option_a_band_gap_896` | $[-1/20,\, +1/20] = [-0.050,\, +0.050]$ | `0.100` | 5 | 4 | $L \ge 896$ | $\ln(20)/352 \approx 0.0085106$ |
| `haldane_option_b_band_gap_896` | $[-1/10,\, +3/20] = [-0.100,\, +0.150]$ | `0.250` | 15 | 14 | $L \ge 896$ | $\ln(20)/352 \approx 0.0085106$ |
| **`haldane_option_c_macro_band_gap_896`** | **$[-3/20,\, +1/4] = [-0.150,\, +0.250]$** | **`0.400`** | **33** | **32** | **$L \ge 896$** | **$\ln(20)/352 \approx 0.0085106$** |

Every theorem takes `enc : MacroBandEnclosures`, containing **exactly one `AnchorEnclosed` hypothesis per unique GPU anchor and temperature** ($33 \times 2 = 66$ fields total).

---

## 2. Formal Architecture & Explicit Trust Boundary

### 2.1 Proved Unconditionally Inside the Lean 4.36.0 Kernel

1. **Concrete Physical Spin-1 Hamiltonian & $D_4$ Symmetry (`PurityBootstrap/Spin1Hamiltonian.lean`, `HaldaneMacroBand/D4IntervalFilter.lean`):**
   Direct definition of `H_spin1 L _ D rotI` on `Spin1Cfg L` ($3^L$-dimensional Hilbert space) with the spin-rotation elements $\{I, R_z, R_4, R_x\}$ generating $D_4$ (where $R_z$ and $R_x$ are involutions and $R_4$ has order $4$ with $R_4^2 = R_z$).
2. **Pure-Kernel Variational MPS Energy Upper Bounds (`HaldaneMacroBand/MPSCerts/Chord_00..31.lean`):**
   All **32 chord variational certificates** ($\chi \in \{18, 20, 22, 26\}$) are proved **completely inside Lean 4's kernel** via `decide +kernel` exact integer/rational transfer-matrix contractions and Rayleigh-quotient endpoint interpolation (`variational_bound`). In the shifted-Hamiltonian convention $H_L(D) + a(D) L I$ (where $a(D) = a_0 + a_1 D > 0$), each chord proves
   $$\frac{E_0(L)}{L} \le -(a_0 + a_1 D) \quad \forall D \in [D_0, D_1],\; \forall \text{ even } L \ge 112.$$
   Modes `r0`, `r1`, and `r2j` indicate $0$, $1$, or $2$ additional deflated subleading directions beyond the leading transfer-matrix mode (`r1` on the Néel wing $[-0.150, -0.110]$, `r0` on $[-0.110, +0.180]$, and `r2j` joint rank-2 deflation on $[+0.180, +0.250]$). Zero external variational trust is assumed.
3. **Canonical One-Per-Anchor Deduplication & Pure-Kernel Shift Rescaling (`AnchorData.lean`, `AnchorShiftBridge.lean`):**
   Each of the 33 unique GPU anchors $D_k$ appears once at its canonical shift $a_{\mathrm{canon}}(D_k)$. Whenever an adjacent chord evaluates the same anchor at a shifted value $a_{\mathrm{chord}}(D_k)$, `AnchorShiftBridge.anchorEnclosed_of_shift_rescale` derives the shifted enclosure purely inside Lean 4 by multiplying both traces by $e^{-b n (a_{\mathrm{chord}} - a_{\mathrm{canon}})}$ using `Z_V_spin1_shift_add`, `Z_V_spin1_nonneg`, and a degree-5 Taylor bracket via `Real.exp_bound` (maximum actual $|x| \le 0.008624$, giving outward remainder $\le 6.67 \times 10^{-16}$), verified by `decide +kernel`.
4. **Pure-Rational Convexity, Continuous-Interval Transfer-Matrix Filter & Coupled Purity Bootstrap (`ConvexTLC.lean`, `D4IntervalFilter.lean`):**
   On each of the 48 sub-chords, `checkSubChordD4` certifies purely over $\mathbb{Q}$ (zero `Real.log`/`Real.exp` in the checker) that:
   - Endpoint supporting tangents and chord secants bound the shifted partition traces $Z_{n,g}(D, a(D), b)$ across every $D \in [D_0 + t_{\mathrm{lo}}(D_1 - D_0),\, D_0 + t_{\mathrm{hi}}(D_1 - D_0)]$, using the weighted traces $V_{n,g}$ to supply endpoint slope data ($\partial_D Z = -b V_{n,g}$ at fixed shift, and $\frac{d}{dD} Z(D, a(D), b) = -b(V_{n,g} + a_1 n Z_{n,g})$ along the affine shift line);
   - All four $D_4$ moment families (trivial $A_1$, grouped $B_1/B_2$, $A_2$, and $E$) satisfy exact signed ray-certificate polynomial caps;
   - The coupled $(r_s = 4, r_t = 8)$ purity bootstrap at inverse temperatures $b \in \{14, 22\}$ contracts below $p_4 \le 0.01$ and $q_4 \le 0.01$ in 4 rounds, proving unique ground state and spectral gap $> \ln(20)/352$ for all even $L \ge 896$ in both `IsHermitian.eigenvalues` and `charpoly.roots` forms.
5. **Independent Mechanical Kernel Verification:**
   - Zero `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `@[extern]`, or `partial def` across all 114 Lean source files (`HaldaneMacroBand`, vendored dependencies, and `lean/scripts`);
   - `lake build --no-build HaldaneMacroBand` exits `0`;
   - `lake env lean scripts/audit_axioms.lean` confirms all 6 exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]`;
   - `lake env lean scripts/replay_root.lean` verifies all 6 exact theorem signatures against concrete `H_spin1`;
   - Fresh kernel replay: `nice -n 15 lake env leanchecker --fresh HaldaneMacroBand` exited `0` in `9,238 s` (`leanprover/lean4:v4.36.0`, receipt in `results/leanchecker_fresh_receipt.json`, bound cryptographically to `MacroBandTheorem.lean` SHA-256 `8e125a3754ec4cfc...`, `MacroBandTheorem.olean` SHA-256 `18246552b4c401fc...`, and `HaldaneMacroBand.olean` SHA-256 `ca494311bf2c8449...`).

### 2.2 Explicit External Trust Boundary (`MacroBandEnclosures`)

The **sole unformalized mathematical hypothesis** of the Lean theorems is `enc : MacroBandEnclosures`, asserting that the 33 canonical rational enclosure tables in `AnchorData.lean` enclose the true shifted thermal partition trace and anisotropy-weighted trace,
$$Z_{n,g}(D_k, a_{\mathrm{canon}}, b) = \operatorname{Tr}\!\left(e^{-b(H_n(D_k, g) + a_{\mathrm{canon}} n I)}\right), \qquad V_{n,g}(D_k, a_{\mathrm{canon}}, b) = \operatorname{Tr}\!\left(e^{-b(H_n(D_k, g) + a_{\mathrm{canon}} n I)} V_n\right),$$
where $V_n = \sum_{i=0}^{n-1} (S_i^z)^2$, for $n \in \{4, \dots, 14\}$, $g \in \{I, R_z, R_4, R_x\}$, and inverse temperatures $b \in \{14, 22\}$ ($33 \times 44 = 1{,}452$ `(anchor, n, seam)` records, each containing both temperatures = $2{,}904$ `(Z, V)` interval pairs).

These 1,452 records were computed in 128-bit integer-enclosed Chebyshev arithmetic (`scripts/chebyshev_enclose_c2_cuda.cu`, `scripts/chebyshev_enclose_c2_cpu.cpp`) on rented 4× RTX 5090 nodes using open-chain Cholesky ground-state shift summaries (`data/certified_open_cholesky_shifts.json`) and 13 Chebyshev coefficient tables (`data/cheb_coeffs_c2/`). The external premise is supported by **five independent verification layers** (with exact scope noted for each):

1. **Exact Pure-Integer Chebyshev Coefficient & Bessel Tail Verification (`scripts/verify_c2_macro_all.py` Gate 4):**
   Independently recomputes exact integer brackets (128-bit output precision, 192-bit internal series scaling) for $e^{bW/2}$ and $I_k(bW/2)$ from scratch (zero floating point, zero external libraries), verifying every coefficient floor and Bessel truncation tail bound across all 13 `data/cheb_coeffs_c2/*.txt` tables and binding all 1,452 production rows to both job manifests and spectral-diameter bounds. *(Note: `data/certified_open_cholesky_shifts.json` stores the certified shift summaries rather than serialized integer Cholesky factors; `scripts/13_certify_open_cholesky_shifts.py --check` replays and verifies all 34 archived `(p_D, S_H)` shift entries—including `S_H = 400`, `-59_400`—on demand.)*
2. **60-Digit Arb (`python-flint`) Exact-Interval Inclusion Preflight (`data/preflight_c2_arb_report.json`):**
   **192/192** exact-interval inclusion checks (48 distinct records × 4 scalar quantities: $Z$ and $V$ at $b \in \{14, 22\}$) across $n \in \{4, 5, 6\}$, all 4 seams, compressed and uncompressed modes, at $D = -0.080$ and $D = +0.125$ (`max_rad_Z2 = 8.07e-11`, `max_rad_V2 = 4.84e-10`), plus **11/11** negative CLI rejection tests (including pre-cast narrowing, spectral-envelope violation, and `S_H * W >= 2^32` divisor-overflow guards on the hardened CPU binary; identical guards are mirrored in the CUDA source). *(Note: CLI pre-cast narrowing and spectral-envelope guards were hardened post-production after verifying all 1,452 frozen production parameters lie strictly within the valid envelope.)*
3. **Bit-Exact GPU == CPU Parity & Recorded Multi-GPU Determinism Checks:**
   - All three production GPU datasets record **40/40** bit-exact GPU == CPU parity checks on $n \in \{4..8\}$ (**120/120** total), every one matching its corresponding production entry bit-for-bit.
   - The replacement negative-wing dataset (`results/enclosures_wing_neg.json`, instance `63720911`) additionally records an all-4-GPU bit-exact `n = 12 I` cross-device consistency gate (`4/4` GPUs bit-identical).
   - Earlier during negative-wing execution, an initial rented node (`63717382`, `machine_id = 136815`) exhibited a reproducible GPU-2 output disagreement on `n = 12 I` diagnostic runs; that instance was immediately terminated, blacklisted, and replaced by `63720911`, contributing **0** anchors to the production dataset (the transient diagnostic outputs from `63717382` were not archived before termination).
4. **1,452/1,452 Floating-Point Lanczos Spectrum Sanity Comparison (`scripts/25_validate_gpu_vs_spectra.py`):**
   Independently compares all 1,452 GPU entries against FP64 Lanczos reference spectra at **both $b = 14$ and $b = 22$** (`b = 22`: `max_Z_rel = 5.04e-10`, `max_V_rel = 1.98e-10` including $10^{-9}$ outward decimal rounding; `b = 14`: `max_Z_under = 0.0`, `max_V_under = 7.94e-14`). This is a floating-point spectrum sanity comparison rather than a certified interval enclosure check.
5. **112/112 Independent Zero-Shared-Code FP64 Bloch Cross-Checks (`scripts/23_n12_bloch_crosscheck.py`):**
   Covering all three production GPU rigs and both extreme endpoints of $[-0.150, +0.250]$ (56 distinct anchor/length/seam/temperature records × 2 scalar quantities `Z` and `V`, using dense FP64 diagonalization on smaller blocks and FP64 sparse Lanczos with a cutoff heuristic tail on larger symmetry sectors; the archived receipts store aggregate per-record FP64 bounds and relative differences without per-block solver-branch or per-block tail logs):

| Receipt File | System Size $n$ (Hilbert Dim) | Anchors Tested | Scalar Checks Passed | Worst Relative Diff |
|---|---:|---|---:|---:|
| `results/n10_bloch_crosscheck.json` | $n = 10$ ($59{,}049$) | $D \in \{-0.050, +0.025\}$ | 32 / 32 (16 records) | `2.12e-13` |
| `results/n12_bloch_crosscheck_opt_b.json` | $n = 12$ ($531{,}441$) | $D \in \{-0.050, +0.025\}$ | 32 / 32 (16 records) | `5.38e-12` |
| `results/n12_bloch_crosscheck_neg30.json` | $n = 12$ ($531{,}441$) | $D = -0.150$ (left extreme) | 16 / 16 (8 records) | `5.83e-12` |
| `results/n12_bloch_crosscheck_pos33.json` | $n = 12$ ($531{,}441$) | $D = +0.165$ (pos wing) | 16 / 16 (8 records) | `4.66e-12` |
| `results/n12_bloch_crosscheck_pos50.json` | $n = 12$ ($531{,}441$) | $D = +0.250$ (right extreme) | 16 / 16 (8 records) | `4.81e-12` |

---

## 3. Complete 32-Chord Verification Summary (`D ∈ [-0.1500, +0.2500]`)

All 32 chords (48 sub-chords total) close at **4 bootstrap rounds ($L \ge 896$, $\gamma_L > \ln(20)/352$)** with largest final certified defect bounds $p_4 = 9.18 \times 10^{-3} \le 0.01$ and $q_4 = 4.76 \times 10^{-3} \le 0.01$ (both on `Chord_16`):

| Chord Module | $D_{\mathrm{lo}}$ | $D_{\mathrm{hi}}$ | $\Delta D$ | MPS $\chi$ | MPS Mode | Sub-Chords $K$ | Rounds ($L_{\min}$) | $\max p_4$ | $\max q_4$ |
|---|---:|---:|---:|---:|---|---:|---|---:|---:|
| `Chord_14` | `-0.1500` | `-0.1475` | `0.0025` | 26 | `r1` | 2 | 4 (`L ≥ 896`) | `6.82e-03` | `2.76e-03` |
| `Chord_15` | `-0.1475` | `-0.1450` | `0.0025` | 26 | `r1` | 1 | 4 (`L ≥ 896`) | `9.03e-03` | `4.22e-03` |
| `Chord_16` | `-0.1450` | `-0.1400` | `0.0050` | 26 | `r1` | 4 | 4 (`L ≥ 896`) | `9.18e-03` | `4.76e-03` |
| `Chord_17` | `-0.1400` | `-0.1350` | `0.0050` | 26 | `r1` | 2 | 4 (`L ≥ 896`) | `2.50e-04` | `5.39e-05` |
| `Chord_18` | `-0.1350` | `-0.1300` | `0.0050` | 26 | `r1` | 1 | 4 (`L ≥ 896`) | `3.23e-04` | `7.90e-05` |
| `Chord_19` | `-0.1300` | `-0.1200` | `0.0100` | 26 | `r1` | 2 | 4 (`L ≥ 896`) | `1.41e-03` | `5.77e-04` |
| `Chord_20` | `-0.1200` | `-0.1100` | `0.0100` | 22 | `r1` | 2 | 4 (`L ≥ 896`) | `4.25e-03` | `2.76e-03` |
| `Chord_21` | `-0.1100` | `-0.1000` | `0.0100` | 22 | `r0` | 2 | 4 (`L ≥ 896`) | `2.03e-04` | `8.69e-05` |
| `Chord_00` | `-0.1000` | `-0.0900` | `0.0100` | 22 | `r0` | 1 | 4 (`L ≥ 896`) | `2.26e-04` | `1.02e-04` |
| `Chord_01` | `-0.0900` | `-0.0800` | `0.0100` | 18 | `r0` | 2 | 4 (`L ≥ 896`) | `1.91e-05` | `8.00e-06` |
| `Chord_02` | `-0.0800` | `-0.0650` | `0.0150` | 22 | `r0` | 1 | 4 (`L ≥ 896`) | `2.64e-04` | `1.36e-04` |
| `Chord_03` | `-0.0650` | `-0.0500` | `0.0150` | 20 | `r0` | 2 | 4 (`L ≥ 896`) | `1.06e-04` | `6.18e-05` |
| `Chord_04` | `-0.0500` | `-0.0250` | `0.0250` | 22 | `r0` | 2 | 4 (`L ≥ 896`) | `1.55e-04` | `9.13e-05` |
| `Chord_05` | `-0.0250` | `+0.0000` | `0.0250` | 22 | `r0` | 1 | 4 (`L ≥ 896`) | `1.74e-03` | `1.41e-03` |
| `Chord_06` | `+0.0000` | `+0.0250` | `0.0250` | 22 | `r0` | 1 | 4 (`L ≥ 896`) | `3.14e-05` | `1.64e-05` |
| `Chord_07` | `+0.0250` | `+0.0500` | `0.0250` | 22 | `r0` | 1 | 4 (`L ≥ 896`) | `1.18e-05` | `5.00e-06` |
| `Chord_08` | `+0.0500` | `+0.0750` | `0.0250` | 22 | `r0` | 1 | 4 (`L ≥ 896`) | `7.60e-06` | `2.60e-06` |
| `Chord_09` | `+0.0750` | `+0.1000` | `0.0250` | 22 | `r0` | 1 | 4 (`L ≥ 896`) | `3.80e-04` | `1.85e-04` |
| `Chord_10` | `+0.1000` | `+0.1150` | `0.0150` | 18 | `r0` | 1 | 4 (`L ≥ 896`) | `4.53e-03` | `3.77e-03` |
| `Chord_11` | `+0.1150` | `+0.1250` | `0.0100` | 18 | `r0` | 1 | 4 (`L ≥ 896`) | `1.39e-05` | `5.10e-06` |
| `Chord_12` | `+0.1250` | `+0.1400` | `0.0150` | 22 | `r0` | 1 | 4 (`L ≥ 896`) | `1.86e-05` | `5.40e-06` |
| `Chord_13` | `+0.1400` | `+0.1500` | `0.0100` | 18 | `r0` | 1 | 4 (`L ≥ 896`) | `2.87e-03` | `1.96e-03` |
| `Chord_22` | `+0.1500` | `+0.1650` | `0.0150` | 22 | `r0` | 1 | 4 (`L ≥ 896`) | `4.79e-03` | `3.02e-03` |
| `Chord_23` | `+0.1650` | `+0.1800` | `0.0150` | 22 | `r0` | 2 | 4 (`L ≥ 896`) | `2.01e-03` | `1.05e-03` |
| `Chord_24` | `+0.1800` | `+0.1950` | `0.0150` | 26 | `r2j` | 2 | 4 (`L ≥ 896`) | `7.34e-05` | `1.53e-05` |
| `Chord_25` | `+0.1950` | `+0.2100` | `0.0150` | 26 | `r2j` | 2 | 4 (`L ≥ 896`) | `5.98e-03` | `3.04e-03` |
| `Chord_26` | `+0.2100` | `+0.2200` | `0.0100` | 26 | `r2j` | 1 | 4 (`L ≥ 896`) | `2.69e-03` | `8.74e-04` |
| `Chord_27` | `+0.2200` | `+0.2300` | `0.0100` | 26 | `r2j` | 2 | 4 (`L ≥ 896`) | `9.68e-04` | `2.24e-04` |
| `Chord_28` | `+0.2300` | `+0.2350` | `0.0050` | 26 | `r2j` | 1 | 4 (`L ≥ 896`) | `1.65e-04` | `1.92e-05` |
| `Chord_29` | `+0.2350` | `+0.2400` | `0.0050` | 26 | `r2j` | 1 | 4 (`L ≥ 896`) | `8.77e-04` | `1.59e-04` |
| `Chord_30` | `+0.2400` | `+0.2450` | `0.0050` | 26 | `r2j` | 1 | 4 (`L ≥ 896`) | `7.42e-03` | `2.65e-03` |
| `Chord_31` | `+0.2450` | `+0.2500` | `0.0050` | 26 | `r2j` | 2 | 4 (`L ≥ 896`) | `5.73e-03` | `1.80e-03` |

---

## 4. GPU Compute & Estimated Billing Accounting (`results/vast_billing_receipt.json`)

All four rented 4× RTX 5090 Vast.ai instances are destroyed and API-verified absent (`all_destroyed_verified: true`). All dollar figures are wall-clock estimates (`elapsed_hr * dph_total`):

| Phase | Instance ID | Rate ($/hr) | Elapsed (hr) | Anchors | Estimated Cost (USD) | Status |
|---|---:|---:|---:|---:|---:|---|
| Option B Core (`[-0.100, +0.150]`) | `63696149` | `2.5778` | `11.7672` | 15 / 15 | `$30.33` | Completed & Destroyed |
| Option C Positive Wing (`+0.165..+0.250`) | `63717354` | `1.8805` | `9.0716` | 10 / 10 | `$17.06` | Completed & Destroyed |
| Option C Negative Wing (`-0.150..-0.110`) | `63720911` | `2.7458` | `5.2124` | 8 / 8 | `$14.31` | Completed & Destroyed |
| Aborted Negative Wing (GPU-2 disagreement) | `63717382` | `2.7364` | `0.4717` | 0 | `$1.29` | Aborted, Blacklisted & Destroyed |
| **Total** | **4 instances** | — | **26.5229** | **33 / 33** | **`$63.00`** | **100% Destroyed & Verified** |

*Note on estimated spend decomposition:* Active production GPU compute across the three completed rigs is estimated at `~$53.30` (under the `$58.00` planned compute budget), plus `$1.29` on aborted instance `63717382`. A 3-hour local controller outage (`08:49–11:48 AEDT`) interrupted the auto-destroy watchers for `63696149` and `63717354`, adding an estimated `~$8.40` of post-completion idle time (inferred from per-anchor run cadence; exact remote completion timestamps were not persisted in the receipts) prior to immediate sync and destruction at `11:49–11:50 AEDT`.

---

## 5. Independent Read-Only Verification

From the repository root, run the pure-stdlib read-only verification gate (creates zero files, writes nothing to disk or `TMPDIR`, and validates pinned-manifest integrity plus every structural, certificate-regeneration, external-receipt, and Lean 4 kernel gate):

```bash
TMPDIR=/nonexistent_ro_dir ./verify_all.sh
```

This single command verifies:
1. Zero Lean escape hatches (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `@[extern]`, `partial def`) across all Lean sources (`HaldaneMacroBand`, vendored dependencies, and `lean/scripts`) using a nested-comment-aware scanner;
2. Zero local user-home or file-URI path leaks across the entire non-`.lake`/non-`audit` repository;
3. Pinned-manifest integrity against `PROVENANCE_SHA256.json` with strict release-inventory completeness;
4. Completeness and exact manifest/raw-dataset/parity/spectral-diameter binding across all 33 anchors (1,452 entries) in `results/enclosures_c2_option_c.json`, plus exact pure-integer verification (128-bit brackets) of all 13 Chebyshev coefficient floors and Bessel tails;
5. Individual-record validation of all 48 distinct Arb records (192 scalar checks) + 11 negative CLI rejections, all 56 distinct FP64 Bloch records (112 scalar checks), full 1,452/1,452 FP64 Lanczos spectrum sanity comparisons at both $b = 14$ and $b = 22$, and per-instance billing reconciliation;
6. Pure-stdlib bit-exact regeneration of all 32 MPS chord certificates (`scripts/22_build_mps_chord_certs.py --check`) and all 32 macro-band filter certificates + canonical `AnchorData.lean` + `MacroBandTheorem.lean` (`scripts/24_emit_macro_band_lean.py --check`);
7. `lake build --no-build HaldaneMacroBand`, exact 6-theorem axiom mapping in `scripts/audit_axioms.lean` (`[propext, Classical.choice, Quot.sound]`), `scripts/replay_root.lean`, and `lake env leanchecker --fresh HaldaneMacroBand`.

---

*Disclosure:* Generative AI tools assisted with developing the Lean formalization, reviewing the implementation, and drafting and revising this report. All mathematical claims rest strictly on the mechanically verified Lean 4.36.0 proofs and reproducible numerical verification artifacts above.
