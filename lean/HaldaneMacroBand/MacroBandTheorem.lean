import Mathlib.Tactic
import HaldaneMacroBand.D4IntervalFilter
import HaldaneMacroBand.AnchorData
import HaldaneMacroBand.Chords.Chord_14
import HaldaneMacroBand.Chords.Chord_15
import HaldaneMacroBand.Chords.Chord_16
import HaldaneMacroBand.Chords.Chord_17
import HaldaneMacroBand.Chords.Chord_18
import HaldaneMacroBand.Chords.Chord_19
import HaldaneMacroBand.Chords.Chord_20
import HaldaneMacroBand.Chords.Chord_21
import HaldaneMacroBand.Chords.Chord_00
import HaldaneMacroBand.Chords.Chord_01
import HaldaneMacroBand.Chords.Chord_02
import HaldaneMacroBand.Chords.Chord_03
import HaldaneMacroBand.Chords.Chord_04
import HaldaneMacroBand.Chords.Chord_05
import HaldaneMacroBand.Chords.Chord_06
import HaldaneMacroBand.Chords.Chord_07
import HaldaneMacroBand.Chords.Chord_08
import HaldaneMacroBand.Chords.Chord_09
import HaldaneMacroBand.Chords.Chord_10
import HaldaneMacroBand.Chords.Chord_11
import HaldaneMacroBand.Chords.Chord_12
import HaldaneMacroBand.Chords.Chord_13
import HaldaneMacroBand.Chords.Chord_22
import HaldaneMacroBand.Chords.Chord_23
import HaldaneMacroBand.Chords.Chord_24
import HaldaneMacroBand.Chords.Chord_25
import HaldaneMacroBand.Chords.Chord_26
import HaldaneMacroBand.Chords.Chord_27
import HaldaneMacroBand.Chords.Chord_28
import HaldaneMacroBand.Chords.Chord_29
import HaldaneMacroBand.Chords.Chord_30
import HaldaneMacroBand.Chords.Chord_31

/-!
# Unbroken Macroscopic Continuous-Band Spin-1 Haldane Gap Theorems (`MacroBandTheorem`)

Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)
Auto-generated deterministically by `scripts/24_emit_macro_band_lean.py` (mode: `option_c_full_32chords`).

Zero `sorry`, zero `native_decide`, zero external variational/symmetry/filter/convexity oracles!
Each unique GPU anchor appears **exactly once** in `MacroBandEnclosures`.
-/

namespace HaldaneMacroBand.MacroBandTheorem

open Matrix PurityBootstrap.Spin1Hamiltonian
open HaldaneMacroBand.D4IntervalFilter HaldaneMacroBand.AnchorData

theorem haldane_option_a_band_gap_896 (enc : MacroBandEnclosures) :
    ∀ D : ℝ, ((-1 / 20) : ℝ) ≤ D → D ≤ ((1 / 20) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : 896 ≤ L,
        ∃ k₀ : Spin1Cfg L,
          (∀ k : Spin1Cfg L,
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
          (∀ k : Spin1Cfg L, k ≠ k₀ →
            Real.log 20 / 352 <
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
                (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀) := by
  intro D hlo hhi L hLeven hLge
  by_cases hc_0_1 : D ≤ (0 : ℝ)
  ·
    by_cases hc_0_0 : D ≤ ((-1 / 40) : ℝ)
    ·
      exact HaldaneMacroBand.Chords.Chord_04.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
    ·
      exact HaldaneMacroBand.Chords.Chord_05.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
  ·
    by_cases hc_2_2 : D ≤ ((1 / 40) : ℝ)
    ·
      exact HaldaneMacroBand.Chords.Chord_06.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
    ·
      exact HaldaneMacroBand.Chords.Chord_07.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)

theorem haldane_option_a_band_gap_896_charpoly (enc : MacroBandEnclosures) :
    ∀ D : ℝ, ((-1 / 20) : ℝ) ≤ D → D ≤ ((1 / 20) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : 896 ≤ L,
        ∃ (E₀ : ℝ) (rest : Multiset ℝ),
          (H_spin1 L (by omega) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
          rest.card + 1 = 3 ^ L ∧
          ∀ E ∈ rest, Real.log 20 / 352 < E - E₀ :=
  fun D hlo hhi L hLeven hLge =>
    charpoly_gap_of_eig_gap (by omega) (haldane_option_a_band_gap_896 enc D hlo hhi L hLeven hLge)


theorem haldane_option_b_band_gap_896 (enc : MacroBandEnclosures) :
    ∀ D : ℝ, ((-1 / 10) : ℝ) ≤ D → D ≤ ((3 / 20) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : 896 ≤ L,
        ∃ k₀ : Spin1Cfg L,
          (∀ k : Spin1Cfg L,
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
          (∀ k : Spin1Cfg L, k ≠ k₀ →
            Real.log 20 / 352 <
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
                (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀) := by
  intro D hlo hhi L hLeven hLge
  by_cases hc_0_6 : D ≤ ((1 / 40) : ℝ)
  ·
    by_cases hc_0_3 : D ≤ ((-1 / 20) : ℝ)
    ·
      by_cases hc_0_1 : D ≤ ((-2 / 25) : ℝ)
      ·
        by_cases hc_0_0 : D ≤ ((-9 / 100) : ℝ)
        ·
          exact HaldaneMacroBand.Chords.Chord_00.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
        ·
          exact HaldaneMacroBand.Chords.Chord_01.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
      ·
        by_cases hc_2_2 : D ≤ ((-13 / 200) : ℝ)
        ·
          exact HaldaneMacroBand.Chords.Chord_02.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
        ·
          exact HaldaneMacroBand.Chords.Chord_03.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
    ·
      by_cases hc_4_5 : D ≤ (0 : ℝ)
      ·
        by_cases hc_4_4 : D ≤ ((-1 / 40) : ℝ)
        ·
          exact HaldaneMacroBand.Chords.Chord_04.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
        ·
          exact HaldaneMacroBand.Chords.Chord_05.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
      ·
        exact HaldaneMacroBand.Chords.Chord_06.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
  ·
    by_cases hc_7_10 : D ≤ ((23 / 200) : ℝ)
    ·
      by_cases hc_7_8 : D ≤ ((3 / 40) : ℝ)
      ·
        by_cases hc_7_7 : D ≤ ((1 / 20) : ℝ)
        ·
          exact HaldaneMacroBand.Chords.Chord_07.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
        ·
          exact HaldaneMacroBand.Chords.Chord_08.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
      ·
        by_cases hc_9_9 : D ≤ ((1 / 10) : ℝ)
        ·
          exact HaldaneMacroBand.Chords.Chord_09.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
        ·
          exact HaldaneMacroBand.Chords.Chord_10.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
    ·
      by_cases hc_11_12 : D ≤ ((7 / 50) : ℝ)
      ·
        by_cases hc_11_11 : D ≤ ((1 / 8) : ℝ)
        ·
          exact HaldaneMacroBand.Chords.Chord_11.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
        ·
          exact HaldaneMacroBand.Chords.Chord_12.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
      ·
        exact HaldaneMacroBand.Chords.Chord_13.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)

theorem haldane_option_b_band_gap_896_charpoly (enc : MacroBandEnclosures) :
    ∀ D : ℝ, ((-1 / 10) : ℝ) ≤ D → D ≤ ((3 / 20) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : 896 ≤ L,
        ∃ (E₀ : ℝ) (rest : Multiset ℝ),
          (H_spin1 L (by omega) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
          rest.card + 1 = 3 ^ L ∧
          ∀ E ∈ rest, Real.log 20 / 352 < E - E₀ :=
  fun D hlo hhi L hLeven hLge =>
    charpoly_gap_of_eig_gap (by omega) (haldane_option_b_band_gap_896 enc D hlo hhi L hLeven hLge)


theorem haldane_option_c_macro_band_gap_896 (enc : MacroBandEnclosures) :
    ∀ D : ℝ, ((-3 / 20) : ℝ) ≤ D → D ≤ ((1 / 4) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : 896 ≤ L,
        ∃ k₀ : Spin1Cfg L,
          (∀ k : Spin1Cfg L,
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
          (∀ k : Spin1Cfg L, k ≠ k₀ →
            Real.log 20 / 352 <
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
                (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀) := by
  intro D hlo hhi L hLeven hLge
  by_cases hc_0_15 : D ≤ ((1 / 20) : ℝ)
  ·
    by_cases hc_0_7 : D ≤ ((-1 / 10) : ℝ)
    ·
      by_cases hc_0_3 : D ≤ ((-27 / 200) : ℝ)
      ·
        by_cases hc_0_1 : D ≤ ((-29 / 200) : ℝ)
        ·
          by_cases hc_0_0 : D ≤ ((-59 / 400) : ℝ)
          ·
            exact HaldaneMacroBand.Chords.Chord_14.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
          ·
            exact HaldaneMacroBand.Chords.Chord_15.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
        ·
          by_cases hc_2_2 : D ≤ ((-7 / 50) : ℝ)
          ·
            exact HaldaneMacroBand.Chords.Chord_16.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
          ·
            exact HaldaneMacroBand.Chords.Chord_17.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
      ·
        by_cases hc_4_5 : D ≤ ((-3 / 25) : ℝ)
        ·
          by_cases hc_4_4 : D ≤ ((-13 / 100) : ℝ)
          ·
            exact HaldaneMacroBand.Chords.Chord_18.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
          ·
            exact HaldaneMacroBand.Chords.Chord_19.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
        ·
          by_cases hc_6_6 : D ≤ ((-11 / 100) : ℝ)
          ·
            exact HaldaneMacroBand.Chords.Chord_20.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
          ·
            exact HaldaneMacroBand.Chords.Chord_21.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
    ·
      by_cases hc_8_11 : D ≤ ((-1 / 20) : ℝ)
      ·
        by_cases hc_8_9 : D ≤ ((-2 / 25) : ℝ)
        ·
          by_cases hc_8_8 : D ≤ ((-9 / 100) : ℝ)
          ·
            exact HaldaneMacroBand.Chords.Chord_00.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
          ·
            exact HaldaneMacroBand.Chords.Chord_01.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
        ·
          by_cases hc_10_10 : D ≤ ((-13 / 200) : ℝ)
          ·
            exact HaldaneMacroBand.Chords.Chord_02.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
          ·
            exact HaldaneMacroBand.Chords.Chord_03.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
      ·
        by_cases hc_12_13 : D ≤ (0 : ℝ)
        ·
          by_cases hc_12_12 : D ≤ ((-1 / 40) : ℝ)
          ·
            exact HaldaneMacroBand.Chords.Chord_04.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
          ·
            exact HaldaneMacroBand.Chords.Chord_05.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
        ·
          by_cases hc_14_14 : D ≤ ((1 / 40) : ℝ)
          ·
            exact HaldaneMacroBand.Chords.Chord_06.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
          ·
            exact HaldaneMacroBand.Chords.Chord_07.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
  ·
    by_cases hc_16_23 : D ≤ ((9 / 50) : ℝ)
    ·
      by_cases hc_16_19 : D ≤ ((1 / 8) : ℝ)
      ·
        by_cases hc_16_17 : D ≤ ((1 / 10) : ℝ)
        ·
          by_cases hc_16_16 : D ≤ ((3 / 40) : ℝ)
          ·
            exact HaldaneMacroBand.Chords.Chord_08.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
          ·
            exact HaldaneMacroBand.Chords.Chord_09.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
        ·
          by_cases hc_18_18 : D ≤ ((23 / 200) : ℝ)
          ·
            exact HaldaneMacroBand.Chords.Chord_10.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
          ·
            exact HaldaneMacroBand.Chords.Chord_11.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
      ·
        by_cases hc_20_21 : D ≤ ((3 / 20) : ℝ)
        ·
          by_cases hc_20_20 : D ≤ ((7 / 50) : ℝ)
          ·
            exact HaldaneMacroBand.Chords.Chord_12.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
          ·
            exact HaldaneMacroBand.Chords.Chord_13.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
        ·
          by_cases hc_22_22 : D ≤ ((33 / 200) : ℝ)
          ·
            exact HaldaneMacroBand.Chords.Chord_22.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
          ·
            exact HaldaneMacroBand.Chords.Chord_23.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
    ·
      by_cases hc_24_27 : D ≤ ((23 / 100) : ℝ)
      ·
        by_cases hc_24_25 : D ≤ ((21 / 100) : ℝ)
        ·
          by_cases hc_24_24 : D ≤ ((39 / 200) : ℝ)
          ·
            exact HaldaneMacroBand.Chords.Chord_24.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
          ·
            exact HaldaneMacroBand.Chords.Chord_25.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
        ·
          by_cases hc_26_26 : D ≤ ((11 / 50) : ℝ)
          ·
            exact HaldaneMacroBand.Chords.Chord_26.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
          ·
            exact HaldaneMacroBand.Chords.Chord_27.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
      ·
        by_cases hc_28_29 : D ≤ ((6 / 25) : ℝ)
        ·
          by_cases hc_28_28 : D ≤ ((47 / 200) : ℝ)
          ·
            exact HaldaneMacroBand.Chords.Chord_28.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
          ·
            exact HaldaneMacroBand.Chords.Chord_29.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
        ·
          by_cases hc_30_30 : D ≤ ((49 / 200) : ℝ)
          ·
            exact HaldaneMacroBand.Chords.Chord_30.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)
          ·
            exact HaldaneMacroBand.Chords.Chord_31.chord_gap_896 enc D (by linarith) (by linarith) L hLeven (by omega)

theorem haldane_option_c_macro_band_gap_896_charpoly (enc : MacroBandEnclosures) :
    ∀ D : ℝ, ((-3 / 20) : ℝ) ≤ D → D ≤ ((1 / 4) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : 896 ≤ L,
        ∃ (E₀ : ℝ) (rest : Multiset ℝ),
          (H_spin1 L (by omega) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
          rest.card + 1 = 3 ^ L ∧
          ∀ E ∈ rest, Real.log 20 / 352 < E - E₀ :=
  fun D hlo hhi L hLeven hLge =>
    charpoly_gap_of_eig_gap (by omega) (haldane_option_c_macro_band_gap_896 enc D hlo hhi L hLeven hLge)



end HaldaneMacroBand.MacroBandTheorem
