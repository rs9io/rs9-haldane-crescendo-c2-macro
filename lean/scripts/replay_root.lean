import HaldaneMacroBand

open Matrix PurityBootstrap.Spin1Hamiltonian
open HaldaneMacroBand.AnchorData HaldaneMacroBand.MacroBandTheorem

#check (haldane_option_a_band_gap_896 :
  MacroBandEnclosures →
  ∀ D : ℝ, ((-1 / 20) : ℝ) ≤ D → D ≤ ((1 / 20) : ℝ) →
    ∀ L : ℕ, Even L → ∀ _hL_ge : 896 ≤ L,
      ∃ k₀ : Spin1Cfg L,
        (∀ k : Spin1Cfg L,
          (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
        (∀ k : Spin1Cfg L, k ≠ k₀ →
          Real.log 20 / 352 <
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀))

#check (haldane_option_a_band_gap_896_charpoly :
  MacroBandEnclosures →
  ∀ D : ℝ, ((-1 / 20) : ℝ) ≤ D → D ≤ ((1 / 20) : ℝ) →
    ∀ L : ℕ, Even L → ∀ _hL_ge : 896 ≤ L,
      ∃ (E₀ : ℝ) (rest : Multiset ℝ),
        (H_spin1 L (by omega) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
        rest.card + 1 = 3 ^ L ∧
        ∀ E ∈ rest, Real.log 20 / 352 < E - E₀)

#check (haldane_option_b_band_gap_896 :
  MacroBandEnclosures →
  ∀ D : ℝ, ((-1 / 10) : ℝ) ≤ D → D ≤ ((3 / 20) : ℝ) →
    ∀ L : ℕ, Even L → ∀ _hL_ge : 896 ≤ L,
      ∃ k₀ : Spin1Cfg L,
        (∀ k : Spin1Cfg L,
          (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
        (∀ k : Spin1Cfg L, k ≠ k₀ →
          Real.log 20 / 352 <
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀))

#check (haldane_option_b_band_gap_896_charpoly :
  MacroBandEnclosures →
  ∀ D : ℝ, ((-1 / 10) : ℝ) ≤ D → D ≤ ((3 / 20) : ℝ) →
    ∀ L : ℕ, Even L → ∀ _hL_ge : 896 ≤ L,
      ∃ (E₀ : ℝ) (rest : Multiset ℝ),
        (H_spin1 L (by omega) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
        rest.card + 1 = 3 ^ L ∧
        ∀ E ∈ rest, Real.log 20 / 352 < E - E₀)

#check (haldane_option_c_macro_band_gap_896 :
  MacroBandEnclosures →
  ∀ D : ℝ, ((-3 / 20) : ℝ) ≤ D → D ≤ ((1 / 4) : ℝ) →
    ∀ L : ℕ, Even L → ∀ _hL_ge : 896 ≤ L,
      ∃ k₀ : Spin1Cfg L,
        (∀ k : Spin1Cfg L,
          (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
        (∀ k : Spin1Cfg L, k ≠ k₀ →
          Real.log 20 / 352 <
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀))

#check (haldane_option_c_macro_band_gap_896_charpoly :
  MacroBandEnclosures →
  ∀ D : ℝ, ((-3 / 20) : ℝ) ≤ D → D ≤ ((1 / 4) : ℝ) →
    ∀ L : ℕ, Even L → ∀ _hL_ge : 896 ≤ L,
      ∃ (E₀ : ℝ) (rest : Multiset ℝ),
        (H_spin1 L (by omega) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
        rest.card + 1 = 3 ^ L ∧
        ∀ E ∈ rest, Real.log 20 / 352 < E - E₀)
