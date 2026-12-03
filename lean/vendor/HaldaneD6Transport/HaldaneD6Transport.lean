import HaldaneD6Transport.MatrixCalculus
import HaldaneD6Transport.SharpenedTransport
import HaldaneD6Transport.CandidateAIntervals
import HaldaneD6Transport.Neg015Intervals
import HaldaneD6Transport.Spin1D6Transfer
import HaldaneD6Transport.D0375D6Certificate

/-!
# `HaldaneD6Transport`: Machine-Checked Sharpened Continuous-Interval Transport & `D_6` 5-Sector Compactness for the Spin-1 Haldane Chain

Author: Dale Richards-Smith, RS9 Systems (rs9.com.au, lab@rs9.com.au)
Date: 1 December 2026

Root module importing all six standalone Lean 4.36.0 submodules built over read-only
`PurityBootstrap` (`8d2bddb5cc61314870ada192b9794078b393a0bb`):

1. `HaldaneD6Transport.MatrixCalculus` — Weyl eigenvalue monotonicity (`weyl_ascEigs_le`,
   `weyl_gap_loss`), exact matrix-exponential Fréchet derivative & divided-difference Hessian
   (`0 ≤ g''(t) ≤ b^2 R^2 / 4`), and pure-rational 12-term exponential brackets
   (`expLower12`, `expUpper12`).
2. `HaldaneD6Transport.SharpenedTransport` — End-to-end sharpened spatial (`spin1_S_transport_sharp`,
   `√(-log S)` `n b / 2`-Lipschitz) and temporal (`spin1_T_transport_sharp`, one-sided Weyl excited-tail
   `exp(m b h)` at ring length `m`, i.e. `exp(2 n b h)` for `m = 2 n`) transport on the concrete
   `3^L × 3^L` physical spin-1 Hamiltonian `H_spin1`, plus pure-kernel `checkSharpSeed` /
   `checkBootstrapChain` drivers (`spin1_bootstrap_chain_gap`, `spin1_bootstrap_chain_charpoly_gap`).
3. `HaldaneD6Transport.CandidateAIntervals` — Sharpened continuous-interval Haldane gap theorems
   around `D_* = +1/4` from the archived Candidate A 88 trace boxes & `L = 112` trial witness:
   - `|D - 1/4| ≤ 4 × 10⁻⁶` (4 rounds, even `L ≥ 896`, `γ_L > log 20 / 368`, 40× wider),
   - `|D - 1/4| ≤ 10⁻⁵` (5 rounds, even `L ≥ 1792`, `γ_L > log 20 / 736`, 10× wider),
   - `|D - 1/4| ≤ 1.7 × 10⁻⁵` (6 rounds, even `L ≥ 3584`, `γ_L > log 20 / 1472`, 17× wider vs. `10⁻⁶`).
4. `HaldaneD6Transport.Neg015Intervals` — Negative-anisotropy `D_* = -3/20` center & sharpened
   continuous-interval Haldane gap theorems from the 88 CUDA-certified 128-bit trace boxes &
   `L = 112` witness (`b = 14, 22`, `a = 1504634 / 10^6 = 752317 / 500000`):
   - Center `D = -3/20` (4 rounds, even `L ≥ 896`, `γ_L > log 20 / 352`),
   - `|D + 3/20| ≤ 1.5 × 10⁻⁵` (4 rounds, even `L ≥ 896`, `γ_L > log 20 / 352`),
   - `|D + 3/20| ≤ 2.5 × 10⁻⁵` (5 rounds, even `L ≥ 1792`, `γ_L > log 20 / 704`),
   - `|D + 3/20| ≤ 2.8 × 10⁻⁵` (6 rounds, even `L ≥ 3584`, `γ_L > log 20 / 1408`).
5. `HaldaneD6Transport.Spin1D6Transfer` — Exact `D_6` 5-sector simultaneous compactness theorem
   (`spin1_D6_sector_moments`) reproducing all 5 twisted physical partition functions
   `g ∈ {rotI, rotZ, rotX, rot6, rot6_2}` in canonical `[0: A1, 1: A2, 2: B, 3: E1, 4: E2]` order
   with exact inverse `L1` error bounds `(1, 1, 1/2, 2/3, 2/3)` for every `n ≥ 4`.
6. `HaldaneD6Transport.D0375D6Certificate` — Pure-kernel degree-16 filter engine (`checkRay16`,
   `polynomial_filter16_ray_tsum`), generic `D_6` degree-16 center extractor
   (`d6_deg16_center_seed_and_tail`), and 12 conditional physical `H_spin1` gap theorems at & around
   `D = +3/8` (`a = 1169211 / 10^6`) for both `ε = 10⁻⁵` (`L ≥ 3072`, `|D - 3/8| ≤ 2 × 10⁻⁶, 4 × 10⁻⁶`)
   and `ε = 10⁻⁶` (`L ≥ 1280`, `|D - 3/8| ≤ 3 × 10⁻⁶, 8 × 10⁻⁶`).

Zero `sorry`, zero `native_decide`, strictly standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.
-/
