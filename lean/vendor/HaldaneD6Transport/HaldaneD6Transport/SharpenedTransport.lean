import HaldaneD6Transport.MatrixCalculus
import PurityBootstrap.Spin1Interval
import Mathlib.Tactic

/-!
# End-to-End Sharpened Purity Transport on Concrete `H_spin1` (`RS9-1420`)

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
Date: 1 December 2026

Connects the matrix-calculus theorems of `HaldaneD6Transport.MatrixCalculus` directly to the
concrete `3^L × 3^L` physical spin-1 Hamiltonian `H_spin1` (`PurityBootstrap.Spin1Hamiltonian`):

1. **General `p / q` Excited-Tail Extraction (`rel_tail_of_temp_transfer`)**:
   extracts the exact relative excited-state tail `∑_{k ≠ k₀} exp(-b (p/q) (E_k - E_{k₀})) ≤ R`
   directly from `Z(b) ≤ U`, `E_{k₀} ≤ 0`, and `(U - 1)^p ≤ R^q`.
2. **Physical Theorem 1A (`spin1_T_transport_sharp`)**:
   exact one-sided Weyl excited-tail transport on `H_spin1_shifted`:
   `T(m, b; D) ≥ (1 + R_* * exp(m * b * h))⁻¹ ^ 2` for all `|D - D_*| ≤ h`.
3. **Physical Theorem 2 (`spin1_S_transport_sharp`)**:
   exact global `√(-log S)` Lipschitz theorem on `H_spin1_shifted` (for every even `n ≥ 4`, `b > 0`,
   and all `D, D_* ∈ ℝ`):
   `√(-log S(n, b; D)) ≤ √(-log S(n, b; D_*)) + (n * b / 2) * |D - D_*|`.
4. **Pure-Kernel Rational Interval Seed (`spin1_sharpened_interval_seed`)** and
   **Generic `r`-Round Bootstrap Checker (`checkBootstrapRounds`, `spin1_bootstrap_rounds_gap`,
   `spin1_bootstrap_rounds_charpoly_gap`)**:
   takes any center `(p_*, R_*)` and radius `h` verified by `decide +kernel`, and produces an
   end-to-end physical uniform spectral gap on `H_spin1 L _ D rotI` for every `D ∈ [D_* - h, D_* + h]`
   and every even `L ≥ n₀ * 2^r`.
-/

namespace HaldaneD6Transport.SharpenedTransport

open scoped BigOperators Matrix
open Matrix PurityBootstrap PurityBootstrap.ExactCertificates PurityBootstrap.MatrixTools
open PurityBootstrap.LieTrotter
open PurityBootstrap.Spin1Hamiltonian PurityBootstrap.Spin1PhysicalGap PurityBootstrap.Spin1Interval
open HaldaneD6Transport.MatrixCalculus

/-! ## Section 1: General `p / q` Temperature-Transfer Tail & Abstract Transport Lemmas -/

/-- Finite `ℓ^r` monotonicity (`r ≥ 1`): `∑_{k ∈ s} u_k^r ≤ (∑_{k ∈ s} u_k)^r` for `u_k ≥ 0`. -/
lemma finset_rpow_sum_le {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ k ∈ s, 0 ≤ u k) {r : ℝ} (hr : 1 ≤ r) :
    ∑ k ∈ s, u k ^ r ≤ (∑ k ∈ s, u k) ^ r := by
  set S := ∑ k ∈ s, u k
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hu
  by_cases hS0 : S = 0
  · have hall0 : ∀ k ∈ s, u k = 0 := (Finset.sum_eq_zero_iff_of_nonneg hu).mp hS0
    have hr_pos : 0 < r := by linarith
    rw [hS0, Real.zero_rpow hr_pos.ne']
    exact (Finset.sum_eq_zero fun k hk => by rw [hall0 k hk, Real.zero_rpow hr_pos.ne']).le
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hterm : ∀ k ∈ s, (u k / S) ^ r ≤ u k / S := fun k hk => by
      have hnn : 0 ≤ u k / S := div_nonneg (hu k hk) hS_pos.le
      have hle1 : u k / S ≤ 1 := (div_le_one hS_pos).mpr (Finset.single_le_sum hu hk)
      by_cases hx0 : u k / S = 0
      · rw [hx0, Real.zero_rpow (by linarith)]
      · have hx_pos : 0 < u k / S := lt_of_le_of_ne hnn (Ne.symm hx0)
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx_pos hle1 hr
    have hsum_le : ∑ k ∈ s, (u k / S) ^ r ≤ 1 := by
      calc ∑ k ∈ s, (u k / S) ^ r
          ≤ ∑ k ∈ s, u k / S := Finset.sum_le_sum hterm
        _ = (∑ k ∈ s, u k) / S := (Finset.sum_div s u S).symm
        _ = 1 := div_self hS_pos.ne'
    have hSr_pos : 0 < S ^ r := Real.rpow_pos_of_pos hS_pos r
    have hmul : (∑ k ∈ s, (u k / S) ^ r) * S ^ r ≤ 1 * S ^ r :=
      mul_le_mul_of_nonneg_right hsum_le hSr_pos.le
    rw [one_mul, Finset.sum_mul] at hmul
    have hrew : ∀ k ∈ s, (u k / S) ^ r * S ^ r = u k ^ r := fun k hk => by
      rw [Real.div_rpow (hu k hk) hS_pos.le, div_mul_cancel₀ _ hSr_pos.ne']
    rwa [Finset.sum_congr rfl hrew] at hmul

/-- **General `p / q` Temperature-Transfer Excited-Tail Extraction**:
for `b > 0`, natural `0 < q ≤ p`, `E_{k₀} ≤ 0`, `1 < U`, `0 ≤ R`, `Z(b) ≤ U`, and `(U - 1)^p ≤ R^q`,
returns the exact relative excited-state tail at target inverse temperature `b' = b * (p / q)`:
`∑_{k ≠ k₀} exp(-b' * (E_k - E_{k₀})) ≤ R`! -/
theorem rel_tail_of_temp_transfer {d : ℕ} (E : Fin d → ℝ) (k₀ : Fin d)
    {b U R : ℝ} {p q : ℕ}
    (hb : 0 < b) (hq : 0 < q) (hqp : q ≤ p)
    (hE0_le : E k₀ ≤ 0) (hU1 : 1 < U) (hR0 : 0 ≤ R)
    (hZb_le : ∑ k : Fin d, Real.exp (-b * E k) ≤ U)
    (hpow : (U - 1) ^ p ≤ R ^ q) :
    ∑ k ∈ Finset.univ.erase k₀, Real.exp (-(b * ((p : ℝ) / (q : ℝ))) * (E k - E k₀)) ≤ R := by
  let s' : Finset (Fin d) := Finset.univ.erase k₀
  have hw0_ge1 : (1 : ℝ) ≤ Real.exp (-b * E k₀) := Real.one_le_exp (by nlinarith)
  let u : Fin d → ℝ := fun k => Real.exp (-b * (E k - E k₀))
  have hu_nn : ∀ k ∈ s', 0 ≤ u k := fun k _ => (Real.exp_pos _).le
  have hsum_u_le : ∑ k ∈ s', u k ≤ U - 1 := by
    have hsplit : ∑ k : Fin d, Real.exp (-b * E k) =
        Real.exp (-b * E k₀) * (1 + ∑ k ∈ s', u k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), mul_add, mul_one, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [u]; rw [← Real.exp_add]; congr 1; ring
    rw [hsplit] at hZb_le
    have hnn : 0 ≤ ∑ k ∈ s', u k := Finset.sum_nonneg hu_nn
    have h1 : 1 + ∑ k ∈ s', u k ≤ U := by nlinarith
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hr : (1 : ℝ) ≤ (p : ℝ) / (q : ℝ) := by
    rw [one_le_div hq_pos]; exact_mod_cast hqp
  have hsum_ur : ∑ k ∈ s', u k ^ ((p : ℝ) / (q : ℝ)) ≤ R := by
    have h1 : ∑ k ∈ s', u k ^ ((p : ℝ) / (q : ℝ)) ≤ (∑ k ∈ s', u k) ^ ((p : ℝ) / (q : ℝ)) :=
      finset_rpow_sum_le s' u hu_nn hr
    have h2 : (∑ k ∈ s', u k) ^ ((p : ℝ) / (q : ℝ)) ≤ (U - 1) ^ ((p : ℝ) / (q : ℝ)) :=
      Real.rpow_le_rpow (Finset.sum_nonneg hu_nn) hsum_u_le (by positivity)
    have h3 : (U - 1) ^ ((p : ℝ) / (q : ℝ)) ≤ R := by
      have hU_pos : 0 < U - 1 := by linarith
      have hpowq : ((U - 1) ^ ((p : ℝ) / (q : ℝ))) ^ q ≤ R ^ q := by
        rw [← Real.rpow_natCast ((U - 1) ^ ((p : ℝ) / (q : ℝ))) q, ← Real.rpow_mul hU_pos.le]
        have hpq : ((p : ℝ) / (q : ℝ)) * (q : ℝ) = (p : ℝ) := div_mul_cancel₀ _ hq_pos.ne'
        rw [hpq, Real.rpow_natCast]; exact hpow
      by_contra hgt; push Not at hgt
      have hlt := pow_lt_pow_left₀ hgt hR0 (Nat.ne_of_gt hq)
      linarith
    exact h1.trans (h2.trans h3)
  have hrew : ∀ k ∈ s', Real.exp (-(b * ((p : ℝ) / (q : ℝ))) * (E k - E k₀)) =
      u k ^ ((p : ℝ) / (q : ℝ)) := fun k _ => by
    dsimp [u]; rw [← Real.exp_mul]; congr 1; ring
  rw [Finset.sum_congr rfl hrew]
  exact hsum_ur

/-- **Abstract Theorem 1A (Excited-Tail Weyl Transport for Temporal Purity)**:
if `E'_k - E'_{k₀} ≥ (E_k - E_{k₀}) - m * h` for all `k ≠ k₀` and
`∑_{k ≠ k₀} exp(-b (E_k - E_{k₀})) ≤ R_*`, then `T' ≥ (1 + R_* * exp(m * b * h))⁻¹ ^ 2`. -/
theorem temporal_purity_weyl_tail_transport {d : ℕ}
    (E E' : Fin d → ℝ) (k₀ : Fin d) {b m h R_star : ℝ}
    (hb : 0 < b) (hR : 0 ≤ R_star)
    (hgap_weyl : ∀ k : Fin d, k ≠ k₀ → (E k - E k₀) - m * h ≤ E' k - E' k₀)
    (htail : ∑ k ∈ Finset.univ.erase k₀, Real.exp (-b * (E k - E k₀)) ≤ R_star) :
    (1 + R_star * Real.exp (m * b * h))⁻¹ ^ 2 ≤
      (∑ k : Fin d, Real.exp (-2 * b * E' k)) / (∑ k : Fin d, Real.exp (-b * E' k)) ^ 2 := by
  let s' : Finset (Fin d) := Finset.univ.erase k₀
  have hR'_le : ∑ k ∈ s', Real.exp (-b * (E' k - E' k₀)) ≤ R_star * Real.exp (m * b * h) := by
    calc ∑ k ∈ s', Real.exp (-b * (E' k - E' k₀))
        ≤ ∑ k ∈ s', Real.exp (-b * ((E k - E k₀) - m * h)) := by
          refine Finset.sum_le_sum fun k hk => Real.exp_le_exp.mpr ?_
          have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
          nlinarith [hgap_weyl k hne]
      _ = ∑ k ∈ s', Real.exp (-b * (E k - E k₀)) * Real.exp (m * b * h) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Real.exp_add]; congr 1; ring
      _ = (∑ k ∈ s', Real.exp (-b * (E k - E k₀))) * Real.exp (m * b * h) := by
          rw [← Finset.sum_mul]
      _ ≤ R_star * Real.exp (m * b * h) :=
          mul_le_mul_of_nonneg_right htail (Real.exp_pos _).le
  set R' := R_star * Real.exp (m * b * h)
  have hR'_nn : 0 ≤ R' := mul_nonneg hR (Real.exp_pos _).le
  have hZ_eq : ∑ k : Fin d, Real.exp (-b * E' k) =
      Real.exp (-b * E' k₀) * (1 + ∑ k ∈ s', Real.exp (-b * (E' k - E' k₀))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), mul_add, mul_one, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  have hZ_pos : 0 < ∑ k : Fin d, Real.exp (-b * E' k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨k₀, Finset.mem_univ k₀⟩
  have hZ_le : ∑ k : Fin d, Real.exp (-b * E' k) ≤ Real.exp (-b * E' k₀) * (1 + R') := by
    rw [hZ_eq]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hZ2_ge : (Real.exp (-b * E' k₀)) ^ 2 ≤ ∑ k : Fin d, Real.exp (-2 * b * E' k) := by
    have hsq : (Real.exp (-b * E' k₀)) ^ 2 = Real.exp (-2 * b * E' k₀) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq]; exact Finset.single_le_sum (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ k₀)
  have h1 : (Real.exp (-b * E' k₀)) ^ 2 / (Real.exp (-b * E' k₀) * (1 + R')) ^ 2 ≤
      (∑ k : Fin d, Real.exp (-2 * b * E' k)) / (∑ k : Fin d, Real.exp (-b * E' k)) ^ 2 := by
    calc (Real.exp (-b * E' k₀)) ^ 2 / (Real.exp (-b * E' k₀) * (1 + R')) ^ 2
        ≤ (Real.exp (-b * E' k₀)) ^ 2 / (∑ k : Fin d, Real.exp (-b * E' k)) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hZ_pos 2)
            (pow_le_pow_left₀ hZ_pos.le hZ_le 2)
      _ ≤ (∑ k : Fin d, Real.exp (-2 * b * E' k)) / (∑ k : Fin d, Real.exp (-b * E' k)) ^ 2 :=
          div_le_div_of_nonneg_right hZ2_ge (sq_nonneg _)
  have hcancel : (Real.exp (-b * E' k₀)) ^ 2 / (Real.exp (-b * E' k₀) * (1 + R')) ^ 2 =
      (1 + R')⁻¹ ^ 2 := by
    have he : Real.exp (-b * E' k₀) ≠ 0 := (Real.exp_pos _).ne'
    have hr1 : 1 + R' ≠ 0 := by linarith
    rw [mul_pow, inv_pow, ← one_div]; field_simp [he, hr1]
  rwa [hcancel] at h1

/-- **Abstract Theorem 2 (Zero-Calculus Global `√(-log S)` Lipschitz Theorem)**:
if `h(D) = 2 g_n(D) - g_{2n}(D) ≥ 0` on `ℝ`, `g_{2n}` has a linear lower tangent at `D_*`,
and `g_n` has a quadratic upper bound with curvature `b^2 n^2 / 4` at `D_*`, then
`√(h(D_* + δ)) ≤ √(h(D_*)) + (n * b / 2) * |δ|` for ALL `δ ∈ ℝ`. -/
theorem sqrt_neg_log_S_lipschitz
    (g_n g_2n : ℝ → ℝ) {D_star n b μ_n μ_2n : ℝ}
    (hn : 0 < n) (hb : 0 < b)
    (hnonneg : ∀ D : ℝ, 0 ≤ 2 * g_n D - g_2n D)
    (hPB : ∀ δ : ℝ, g_2n D_star - b * δ * μ_2n ≤ g_2n (D_star + δ))
    (hGTH : ∀ δ : ℝ, g_n (D_star + δ) ≤ g_n D_star - b * δ * μ_n + (b ^ 2 * n ^ 2 / 8) * δ ^ 2) :
    ∀ δ : ℝ,
      Real.sqrt (2 * g_n (D_star + δ) - g_2n (D_star + δ)) ≤
        Real.sqrt (2 * g_n D_star - g_2n D_star) + (n * b / 2) * |δ| := by
  let h : ℝ → ℝ := fun D => 2 * g_n D - g_2n D
  let α : ℝ := b * (2 * μ_n - μ_2n)
  have hquad : ∀ δ : ℝ, h (D_star + δ) ≤ h D_star - α * δ + (b ^ 2 * n ^ 2 / 4) * δ ^ 2 := fun δ => by
    dsimp [h, α]; linarith [hPB δ, hGTH δ]
  have h0_nn : 0 ≤ h D_star := hnonneg D_star
  have hα_sq : α ^ 2 ≤ (n * b) ^ 2 * h D_star := by
    have hbn_pos : 0 < b ^ 2 * n ^ 2 := by positivity
    let δ₀ : ℝ := 2 * α / (b ^ 2 * n ^ 2)
    have hge0 : 0 ≤ h (D_star + δ₀) := hnonneg (D_star + δ₀)
    have hle := hquad δ₀
    have hsimp : h D_star - α * δ₀ + (b ^ 2 * n ^ 2 / 4) * δ₀ ^ 2 =
        h D_star - α ^ 2 / (b ^ 2 * n ^ 2) := by
      dsimp [δ₀]; field_simp [hbn_pos.ne']; ring
    rw [hsimp] at hle
    have hdiv : α ^ 2 / (b ^ 2 * n ^ 2) ≤ h D_star := by linarith
    have hmul := (div_le_iff₀ hbn_pos).mp hdiv
    nlinarith
  have hα_abs : |α| ≤ n * b * Real.sqrt (h D_star) := by
    have hsq : |α| ^ 2 ≤ (n * b * Real.sqrt (h D_star)) ^ 2 := by
      rw [sq_abs, mul_pow (n * b) (Real.sqrt (h D_star)), Real.sq_sqrt h0_nn]
      exact hα_sq
    nlinarith [abs_nonneg α, mul_nonneg (mul_nonneg hn.le hb.le) (Real.sqrt_nonneg (h D_star))]
  intro δ
  have hle_sq : h (D_star + δ) ≤ (Real.sqrt (h D_star) + (n * b / 2) * |δ|) ^ 2 := by
    have h1 := hquad δ
    have h2 : -α * δ ≤ |α| * |δ| := by
      have := neg_le_abs (α * δ); rw [abs_mul] at this; linarith
    have h3 : |α| * |δ| ≤ n * b * Real.sqrt (h D_star) * |δ| :=
      mul_le_mul_of_nonneg_right hα_abs (abs_nonneg δ)
    have hsq_exp : (Real.sqrt (h D_star) + (n * b / 2) * |δ|) ^ 2 =
        h D_star + n * b * Real.sqrt (h D_star) * |δ| + (b ^ 2 * n ^ 2 / 4) * δ ^ 2 := by
      rw [add_sq, Real.sq_sqrt h0_nn, mul_pow, sq_abs]; ring
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt (h D_star) + (n * b / 2) * |δ| := by positivity
  calc Real.sqrt (h (D_star + δ))
      ≤ Real.sqrt ((Real.sqrt (h D_star) + (n * b / 2) * |δ|) ^ 2) := Real.sqrt_le_sqrt hle_sq
    _ = Real.sqrt (h D_star) + (n * b / 2) * |δ| := Real.sqrt_sq hrhs_nn

/-! ## Section 2: Concrete Physical `H_spin1` Anisotropy Operator & Theorems 1A & 2 -/

/-- Pure anisotropy occupation operator `V_spin1 n = ∑_{j=0}^{n-1} (S_j^z)^2`. -/
def V_spin1 (n : ℕ) : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ :=
  ∑ j : Fin n, singleSite n j SzSq_mat

lemma V_spin1_isHermitian (n : ℕ) : (V_spin1 n).IsHermitian := by
  have h := H_aniso_isHermitian n 1
  unfold H_aniso at h
  simpa [V_spin1] using h

lemma H_spin1_shifted_add_smul_V (n : ℕ) (hn : 3 ≤ n) (D_star δ a : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) :
    H_spin1_shifted n hn (D_star + δ) a g =
      H_spin1_shifted n hn D_star a g + δ • V_spin1 n := by
  unfold H_spin1_shifted H_spin1 H_aniso V_spin1
  rw [add_smul]; abel

lemma V_spin1_quad_bounds (n : ℕ) (v : Spin1Cfg n → ℝ) :
    0 ≤ dotProduct v ((V_spin1 n) *ᵥ v) ∧
      dotProduct v ((V_spin1 n) *ᵥ v) ≤ (n : ℝ) * dotProduct v v := by
  have hdiag : V_spin1 n = Matrix.diagonal (fun σ : Spin1Cfg n => ∑ j : Fin n, SzSq_mat (σ j) (σ j)) := by
    have h := H_onsite_eq_diagonal n 1 0
    have heq : H_onsite n 1 0 = V_spin1 n := by
      unfold H_onsite V_spin1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hv : V_mat 1 0 = SzSq_mat := by
        rw [V_mat_eq]; simp
      rw [hv]
    have hvdiag : ∀ σ : Spin1Cfg n, (∑ j : Fin n, V_mat 1 0 (σ j) (σ j)) =
        ∑ j : Fin n, SzSq_mat (σ j) (σ j) := fun σ =>
      Finset.sum_congr rfl fun j _ => by rw [V_mat_eq]; simp
    rw [← heq, h]; congr 1; funext σ; exact hvdiag σ
  rw [hdiag]
  have hq : dotProduct v (Matrix.diagonal (fun σ : Spin1Cfg n => ∑ j : Fin n, SzSq_mat (σ j) (σ j)) *ᵥ v) =
      ∑ σ : Spin1Cfg n, (∑ j : Fin n, SzSq_mat (σ j) (σ j)) * v σ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun σ _ => by ring
  have hvv : dotProduct v v = ∑ σ : Spin1Cfg n, v σ ^ 2 := by
    simp only [dotProduct]; refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hq, hvv, Finset.mul_sum]
  have hsite : ∀ (σ : Spin1Cfg n) (j : Fin n), 0 ≤ SzSq_mat (σ j) (σ j) ∧ SzSq_mat (σ j) (σ j) ≤ 1 := by
    intro σ j
    generalize σ j = x
    fin_cases x <;> norm_num [SzSq_mat]
  constructor
  · exact Finset.sum_nonneg fun σ _ =>
      mul_nonneg (Finset.sum_nonneg fun j _ => (hsite σ j).1) (sq_nonneg _)
  · refine Finset.sum_le_sum fun σ _ => ?_
    have hle : ∑ j : Fin n, SzSq_mat (σ j) (σ j) ≤ (n : ℝ) := by
      calc ∑ j : Fin n, SzSq_mat (σ j) (σ j)
          ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hsite σ j).2
        _ = (n : ℝ) := by simp
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- **Physical Theorem 1A on Concrete `H_spin1`** (Excited-Tail Weyl Transport):
if at `D_*` the ascending shifted spectrum of `H_spin1_shifted m hm D_* a rotI` satisfies
`∑_{k ≠ 0} exp(-b (E_k↑ - E_0↑)) ≤ R_*`, then for EVERY `D` with `|D - D_*| ≤ h`,
`(1 + R_* * exp(m * b * h))⁻¹ ^ 2 ≤ (spin1SpectralSystem D a).toPuritySystem1D.T m b`. -/
theorem spin1_T_transport_sharp {m : ℕ} (hm_even : Even m) (hm4 : 4 ≤ m)
    {b D_star D a h R_star : ℝ}
    (hb : 0 < b) (hR : 0 ≤ R_star) (hdist : |D - D_star| ≤ h)
    (htail :
      let hH0 := H_spin1_shifted_isHermitian m (by omega) D_star a rotI
      let k0 : Fin (Fintype.card (Spin1Cfg m)) := ⟨0, Fintype.card_pos⟩
      ∑ k ∈ Finset.univ.erase k0,
        Real.exp (-b * (ascEigs hH0 k - ascEigs hH0 k0)) ≤ R_star) :
    (1 + R_star * Real.exp ((m : ℝ) * b * h))⁻¹ ^ 2 ≤
      (spin1SpectralSystem D a).toPuritySystem1D.T m b := by
  let hH0 := H_spin1_shifted_isHermitian m (by omega) D_star a rotI
  let hH1 := H_spin1_shifted_isHermitian m (by omega) D a rotI
  let k0 : Fin (Fintype.card (Spin1Cfg m)) := ⟨0, Fintype.card_pos⟩
  have hH_eq : H_spin1_shifted m (by omega) D a rotI =
      H_spin1_shifted m (by omega) D_star a rotI + (D - D_star) • V_spin1 m := by
    have := H_spin1_shifted_add_smul_V m (by omega) D_star (D - D_star) a rotI
    simpa [add_sub_cancel] using this
  have hgap_weyl : ∀ k : Fin (Fintype.card (Spin1Cfg m)), k ≠ k0 →
      (ascEigs hH0 k - ascEigs hH0 k0) - (m : ℝ) * h ≤ ascEigs hH1 k - ascEigs hH1 k0 := by
    intro k _
    have hquad_diff : ∀ v : Spin1Cfg m → ℝ,
        dotProduct v (H_spin1_shifted m (by omega) D a rotI *ᵥ v) =
        dotProduct v (H_spin1_shifted m (by omega) D_star a rotI *ᵥ v) +
        (D - D_star) * dotProduct v (V_spin1 m *ᵥ v) := fun v => by
      rw [hH_eq, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rcases le_total D_star D with hle | hge
    · have hδ_nn : 0 ≤ D - D_star := sub_nonneg.mpr hle
      have hδ_le : D - D_star ≤ h := by
        have := (abs_le.mp hdist).2; linarith
      have hw := weyl_gap_loss hH0 hH1 (c_lo := 0) (c_hi := (D - D_star) * (m : ℝ))
        (fun v => by
          rw [hquad_diff v, zero_mul, add_zero]
          have := mul_nonneg hδ_nn (V_spin1_quad_bounds m v).1; linarith)
        (fun v => by
          rw [hquad_diff v]
          have := mul_le_mul_of_nonneg_left (V_spin1_quad_bounds m v).2 hδ_nn
          nlinarith) k k0
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hmh : (D - D_star) * (m : ℝ) ≤ (m : ℝ) * h := by nlinarith
      linarith
    · have hδ_np : D - D_star ≤ 0 := sub_nonpos.mpr hge
      have hδ_ge : -h ≤ D - D_star := (abs_le.mp hdist).1
      have hw := weyl_gap_loss hH0 hH1 (c_lo := (D - D_star) * (m : ℝ)) (c_hi := 0)
        (fun v => by
          rw [hquad_diff v]
          have := mul_le_mul_of_nonpos_left (V_spin1_quad_bounds m v).2 hδ_np
          nlinarith)
        (fun v => by
          rw [hquad_diff v, zero_mul, add_zero]
          have := mul_nonpos_of_nonpos_of_nonneg hδ_np (V_spin1_quad_bounds m v).1
          linarith) k k0
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hmh : -((D - D_star) * (m : ℝ)) ≤ (m : ℝ) * h := by nlinarith
      linarith
  have habs := temporal_purity_weyl_tail_transport (ascEigs hH0) (ascEigs hH1) k0 hb hR hgap_weyl htail
  have hTeq : (spin1SpectralSystem D a).toPuritySystem1D.T m b =
      (∑ k : Fin (Fintype.card (Spin1Cfg m)), Real.exp (-2 * b * ascEigs hH1 k)) /
      (∑ k : Fin (Fintype.card (Spin1Cfg m)), Real.exp (-b * ascEigs hH1 k)) ^ 2 := by
    unfold PuritySystem1D.T
    change (spin1SpectralSystem D a).Z m (2 * b) / ((spin1SpectralSystem D a).Z m b) ^ 2 = _
    have hZ1 : (spin1SpectralSystem D a).Z m b =
        ∑ k : Fin (Fintype.card (Spin1Cfg m)), Real.exp (-b * ascEigs hH1 k) := by
      rw [spin1SpectralSystem_Z_eq D a hm_even hm4 hb,
        Z_spin1_eq_matZ_shifted m (by omega) D a rotI b, matZ_eq_sum_ascEigs hH1 b]
    have hZ2 : (spin1SpectralSystem D a).Z m (2 * b) =
        ∑ k : Fin (Fintype.card (Spin1Cfg m)), Real.exp (-2 * b * ascEigs hH1 k) := by
      rw [spin1SpectralSystem_Z_eq D a hm_even hm4 (by linarith),
        Z_spin1_eq_matZ_shifted m (by omega) D a rotI (2 * b), matZ_eq_sum_ascEigs hH1 (2 * b)]
      refine Finset.sum_congr rfl fun k _ => by congr 1; ring
    rw [hZ1, hZ2]
  rw [hTeq]; exact habs

/-- **Physical Theorem 2 on Concrete `H_spin1`** (Global `√(-log S)` Lipschitz):
for every even `n ≥ 4`, `b > 0`, and ALL `D_star, D, a ∈ ℝ`,
`√(-log S(n, b; D)) ≤ √(-log S(n, b; D_*)) + (n * b / 2) * |D - D_*|`. -/
theorem spin1_S_transport_sharp {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    {b : ℝ} (hb : 0 < b) (D_star D a : ℝ) :
    Real.sqrt (-Real.log ((spin1SpectralSystem D a).toPuritySystem1D.S n b)) ≤
      Real.sqrt (-Real.log ((spin1SpectralSystem D_star a).toPuritySystem1D.S n b)) +
        ((n : ℝ) * b / 2) * |D - D_star| := by
  let g_n : ℝ → ℝ := fun D' => Real.log (Z_spin1 n (by omega) D' a rotI b)
  let g_2n : ℝ → ℝ := fun D' => Real.log (Z_spin1 (2 * n) (by omega) D' a rotI b)
  have hZ_eq : ∀ (m : ℕ) (hm_even : Even m) (hm4 : 4 ≤ m) (D' : ℝ),
      (spin1SpectralSystem D' a).Z m b = Z_spin1 m (by omega) D' a rotI b := fun m hm_even hm4 D' =>
    spin1SpectralSystem_Z_eq D' a hm_even hm4 hb
  have hZ_pos : ∀ (m : ℕ) (hm3 : 3 ≤ m) (D' : ℝ), 0 < Z_spin1 m hm3 D' a rotI b := fun m hm3 D' => by
    rw [Z_spin1_eq_matZ_shifted m hm3 D' a rotI b]
    exact matZ_pos _ _ b
  have h2n_even : Even (2 * n) := ⟨n, by omega⟩
  have hS_log : ∀ D' : ℝ,
      2 * g_n D' - g_2n D' = -Real.log ((spin1SpectralSystem D' a).toPuritySystem1D.S n b) := fun D' => by
    unfold PuritySystem1D.S
    change 2 * g_n D' - g_2n D' =
      -Real.log ((spin1SpectralSystem D' a).Z (2 * n) b / ((spin1SpectralSystem D' a).Z n b) ^ 2)
    rw [hZ_eq (2 * n) h2n_even (by omega) D', hZ_eq n hn_even hn4 D']
    have hp1 : 0 < Z_spin1 n (by omega) D' a rotI b := hZ_pos n (by omega) D'
    have hp2 : 0 < Z_spin1 (2 * n) (by omega) D' a rotI b := hZ_pos (2 * n) (by omega) D'
    rw [Real.log_div hp2.ne' (pow_ne_zero 2 hp1.ne'), Real.log_pow]
    dsimp [g_n, g_2n]; push_cast; ring
  have hnonneg : ∀ D' : ℝ, 0 ≤ 2 * g_n D' - g_2n D' := fun D' => by
    rw [hS_log D']
    have hS_pos : 0 < (spin1SpectralSystem D' a).toPuritySystem1D.S n b := by
      unfold PuritySystem1D.S
      exact div_pos ((spin1SpectralSystem D' a).Z_pos (by rcases hn_even with ⟨k, rfl⟩; exact ⟨2 * k, by omega⟩) (by omega) hb)
        (pow_pos ((spin1SpectralSystem D' a).Z_pos hn_even hn4 hb) 2)
    have hS_le1 : (spin1SpectralSystem D' a).toPuritySystem1D.S n b ≤ 1 :=
      (spin1SpectralSystem D' a).toPuritySystem1D.S_le_one n b hn_even hn4 hb
    have := Real.log_nonpos hS_pos.le hS_le1
    linarith
  have h2n_bounds := log_matZ_tangent_and_quad_bounds
    (H_spin1_shifted_isHermitian (2 * n) (by omega) D_star a rotI)
    (V_spin1_isHermitian (2 * n)) b
    (fun v => (V_spin1_quad_bounds (2 * n) v).1)
    (fun v => (V_spin1_quad_bounds (2 * n) v).2)
  have hn_bounds := log_matZ_tangent_and_quad_bounds
    (H_spin1_shifted_isHermitian n (by omega) D_star a rotI)
    (V_spin1_isHermitian n) b
    (fun v => (V_spin1_quad_bounds n v).1)
    (fun v => (V_spin1_quad_bounds n v).2)
  have hPB : ∀ δ : ℝ,
      g_2n D_star - b * δ *
        (Matrix.trace (NormedSpace.exp ((-b) • H_spin1_shifted (2 * n) (by omega) D_star a rotI) * V_spin1 (2 * n)) /
          matZ (H_spin1_shifted (2 * n) (by omega) D_star a rotI)
            (H_spin1_shifted_isHermitian (2 * n) (by omega) D_star a rotI) b) ≤
      g_2n (D_star + δ) := fun δ => by
    dsimp [g_2n]
    rw [Z_spin1_eq_matZ_shifted (2 * n) (by omega) D_star a rotI b,
      Z_spin1_eq_matZ_shifted (2 * n) (by omega) (D_star + δ) a rotI b]
    have hHδ : (H_spin1_shifted (2 * n) (by omega) D_star a rotI + δ • V_spin1 (2 * n)).IsHermitian := by
      rw [← H_spin1_shifted_add_smul_V (2 * n) (by omega) D_star δ a rotI]
      exact H_spin1_shifted_isHermitian (2 * n) (by omega) (D_star + δ) a rotI
    have hmat_eq : matZ (H_spin1_shifted (2 * n) (by omega) (D_star + δ) a rotI)
        (H_spin1_shifted_isHermitian (2 * n) (by omega) (D_star + δ) a rotI) b =
        matZ (H_spin1_shifted (2 * n) (by omega) D_star a rotI + δ • V_spin1 (2 * n)) hHδ b := by
      rw [← trace_exp_eq_matZ, ← trace_exp_eq_matZ, H_spin1_shifted_add_smul_V]
    rw [hmat_eq]
    exact h2n_bounds.1 δ hHδ
  have hGTH : ∀ δ : ℝ,
      g_n (D_star + δ) ≤
      g_n D_star - b * δ *
        (Matrix.trace (NormedSpace.exp ((-b) • H_spin1_shifted n (by omega) D_star a rotI) * V_spin1 n) /
          matZ (H_spin1_shifted n (by omega) D_star a rotI)
            (H_spin1_shifted_isHermitian n (by omega) D_star a rotI) b) +
        (b ^ 2 * (n : ℝ) ^ 2 / 8) * δ ^ 2 := fun δ => by
    dsimp [g_n]
    rw [Z_spin1_eq_matZ_shifted n (by omega) D_star a rotI b,
      Z_spin1_eq_matZ_shifted n (by omega) (D_star + δ) a rotI b]
    have hHδ : (H_spin1_shifted n (by omega) D_star a rotI + δ • V_spin1 n).IsHermitian := by
      rw [← H_spin1_shifted_add_smul_V n (by omega) D_star δ a rotI]
      exact H_spin1_shifted_isHermitian n (by omega) (D_star + δ) a rotI
    have hmat_eq : matZ (H_spin1_shifted n (by omega) (D_star + δ) a rotI)
        (H_spin1_shifted_isHermitian n (by omega) (D_star + δ) a rotI) b =
        matZ (H_spin1_shifted n (by omega) D_star a rotI + δ • V_spin1 n) hHδ b := by
      rw [← trace_exp_eq_matZ, ← trace_exp_eq_matZ, H_spin1_shifted_add_smul_V]
    rw [hmat_eq]
    exact hn_bounds.2 δ hHδ
  have hlip := sqrt_neg_log_S_lipschitz g_n g_2n (D_star := D_star) (n := (n : ℝ)) (b := b)
    (by exact_mod_cast (by omega : 0 < n)) hb hnonneg hPB hGTH (D - D_star)
  have hD_add : D_star + (D - D_star) = D := by ring
  rw [hD_add, hS_log D, hS_log D_star] at hlip
  exact hlip

/-! ## Section 3: Pure-Kernel Rational Interval Seed & Generic `r`-Round Bootstrap Engine -/

/-- Decidable pure-kernel checker for sharpened interval round-0 transport (`decide +kernel`). -/
def checkSharpSeed (n0 : ℕ) (b0 p_star R_star u h P0 Q0 : ℚ) : Bool :=
  let w : ℚ := u + ((n0 : ℚ) * b0 / 2) * h
  let x : ℚ := (2 * (n0 : ℚ)) * b0 * h
  decide (0 < b0) &&
  decide (p_star < 1) &&
  decide (0 ≤ R_star) &&
  decide (0 ≤ u) &&
  decide (0 ≤ h) &&
  decide (w ^ 2 ≤ 1) &&
  decide (x ≤ 1) &&
  decide ((1 : ℚ) ≤ (1 - p_star) * expLower12 (u ^ 2)) &&
  decide ((1 - P0) * expUpper12 (w ^ 2) ≤ 1) &&
  decide ((1 - Q0) * (1 + R_star * expUpper12 x) ^ 2 ≤ 1)

/-- **Master Pure-Kernel Physical Interval Seed Theorem**:
from a center spatial defect `1 - S(n0, b0; D_*) ≤ p_*`, center ascending excited tail
`∑_{k ≠ 0} exp(-b0 (E_k↑ - E_0↑)) ≤ R_*` at length `2 n0`, and `checkSharpSeed ... = true`,
proves for EVERY `D` with `|D - D_*| ≤ h`:
`1 - S(n0, b0; D) ≤ P0` and `1 - T(2 n0, b0; D) ≤ Q0`! -/
theorem spin1_sharpened_interval_seed {n0 : ℕ} (hn_even : Even n0) (hn4 : 4 ≤ n0)
    (b0 p_star R_star u h P0 Q0 : ℚ)
    (hcheck : checkSharpSeed n0 b0 p_star R_star u h P0 Q0 = true)
    (D_star D a : ℝ) (hdist : |D - D_star| ≤ (h : ℝ))
    (hS_center : 1 - (spin1SpectralSystem D_star a).toPuritySystem1D.S n0 (b0 : ℝ) ≤ (p_star : ℝ))
    (htail_center :
      let hH0 := H_spin1_shifted_isHermitian (2 * n0) (by omega) D_star a rotI
      let k0 : Fin (Fintype.card (Spin1Cfg (2 * n0))) := ⟨0, Fintype.card_pos⟩
      ∑ k ∈ Finset.univ.erase k0,
        Real.exp (-(b0 : ℝ) * (ascEigs hH0 k - ascEigs hH0 k0)) ≤ (R_star : ℝ)) :
    1 - (spin1SpectralSystem D a).toPuritySystem1D.S n0 (b0 : ℝ) ≤ (P0 : ℝ) ∧
    1 - (spin1SpectralSystem D a).toPuritySystem1D.T (2 * n0) (b0 : ℝ) ≤ (Q0 : ℝ) := by
  unfold checkSharpSeed at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0, hp1⟩, hR0⟩, hu0⟩, hh0⟩, hw2⟩, hx1⟩, hc1⟩, hc2⟩, hc3⟩
  have hb_R : (0 : ℝ) < (b0 : ℝ) := by exact_mod_cast hb0
  have h2n_even : Even (2 * n0) := ⟨n0, by omega⟩
  constructor
  · -- Spatial purity transport via Theorem 2 + 12-term exponential bracket
    have hlip := spin1_S_transport_sharp hn_even hn4 hb_R D_star D a
    have hsqrt_star : Real.sqrt (-Real.log ((spin1SpectralSystem D_star a).toPuritySystem1D.S n0 (b0 : ℝ))) ≤ (u : ℝ) :=
      sqrt_neg_log_le_of_expLower12 hp1 hu0 (by linarith) hc1
    set w : ℚ := u + ((n0 : ℚ) * b0 / 2) * h
    have hsqrt_D : Real.sqrt (-Real.log ((spin1SpectralSystem D a).toPuritySystem1D.S n0 (b0 : ℝ))) ≤ (w : ℝ) := by
      have hnb_nn : (0 : ℝ) ≤ (n0 : ℝ) * (b0 : ℝ) / 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hdist hnb_nn
      dsimp [w]; push_cast; linarith
    have hS'_pos : 0 < (spin1SpectralSystem D a).toPuritySystem1D.S n0 (b0 : ℝ) := by
      unfold PuritySystem1D.S
      exact div_pos ((spin1SpectralSystem D a).Z_pos h2n_even (by omega) hb_R)
        (pow_pos ((spin1SpectralSystem D a).Z_pos hn_even hn4 hb_R) 2)
    have hS'_le1 : (spin1SpectralSystem D a).toPuritySystem1D.S n0 (b0 : ℝ) ≤ 1 :=
      (spin1SpectralSystem D a).toPuritySystem1D.S_le_one n0 (b0 : ℝ) hn_even hn4 hb_R
    have hw0 : (0 : ℚ) ≤ w := by dsimp [w]; positivity
    exact spatial_defect_le_of_expUpper12 hS'_pos hS'_le1 hw0 hw2 hsqrt_D hc2
  · -- Temporal purity transport via Theorem 1A + 12-term exponential bracket
    have hT := spin1_T_transport_sharp h2n_even (by omega) hb_R (by exact_mod_cast hR0) hdist htail_center
    set x : ℚ := (2 * (n0 : ℚ)) * b0 * h
    have hx0 : (0 : ℚ) ≤ x := by dsimp [x]; positivity
    have hQ := temporal_defect_le_of_expUpper12 hR0 hx0 hx1 hc3
    have hx_R : (x : ℝ) = ((2 * n0 : ℕ) : ℝ) * (b0 : ℝ) * (h : ℝ) := by
      dsimp [x]; push_cast; ring
    rw [hx_R] at hQ
    linarith

/-- Recursive pure-kernel checker for `r` upward-rounded coupled bootstrap rounds (`decide +kernel`).
Takes the full list `[(P_0, Q_0), (P_1, Q_1), ..., (P_r, Q_r)]` and verifies:
- Every intermediate `(p, q)` satisfies `0 ≤ p < 1`, `0 ≤ q < 1`,
- Every consecutive transition satisfies exact `ceilGrid7 (fQ (...)) = next`,
- Final `(P_r, Q_r)` satisfies `P_r < 1/100 ∧ Q_r < 1/100`. -/
def checkBootstrapChain : List (ℚ × ℚ) → Bool
  | [] => false
  | [(p, q)] => decide (0 ≤ p) && decide (p < 1 / 100) && decide (0 ≤ q) && decide (q < 1 / 100)
  | (p, q) :: (p', q') :: rest =>
      decide (0 ≤ p) && decide (p < 1) &&
      decide (0 ≤ q) && decide (q < 1) &&
      decide (p' < 1) &&
      decide (ceilGrid7 (fQ (1 - (1 - p) ^ 2 * (1 - q))) = p') &&
      decide (ceilGrid7 (fQ (1 - (1 - q) ^ 2 * (1 - p'))) = q') &&
      checkBootstrapChain ((p', q') :: rest)

lemma bootstrap_chain_propagate (sys : PuritySystem1D) :
    ∀ (chain : List (ℚ × ℚ)) (n : ℕ) (b : ℝ),
      Even n → 4 ≤ n → 0 < b →
      checkBootstrapChain chain = true →
      match chain with
      | [] => True
      | (p0, q0) :: _ =>
          1 - sys.S n b ≤ (p0 : ℝ) →
          1 - sys.T (2 * n) b ≤ (q0 : ℝ) →
          1 - sys.S (n * 2 ^ (chain.length - 1)) (b * (2 : ℝ) ^ (chain.length - 1)) < 1 / 100 ∧
          1 - sys.T (2 * (n * 2 ^ (chain.length - 1))) (b * (2 : ℝ) ^ (chain.length - 1)) < 1 / 100
  | [], _, _, _, _, _, hchk => by simp [checkBootstrapChain] at hchk
  | [(p0, q0)], n, b, _, _, _, hchk => by
      intro hS hT
      simp only [checkBootstrapChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨_, hp⟩, _⟩, hq⟩
      simp only [List.length_singleton, Nat.sub_self, pow_zero, mul_one]
      have hpR : (p0 : ℝ) < 1 / 100 := by
        have h : (p0 : ℝ) < ((1 / 100 : ℚ) : ℝ) := by exact_mod_cast hp
        simpa using h
      have hqR : (q0 : ℝ) < 1 / 100 := by
        have h : (q0 : ℝ) < ((1 / 100 : ℚ) : ℝ) := by exact_mod_cast hq
        simpa using h
      exact ⟨lt_of_le_of_lt hS hpR, lt_of_le_of_lt hT hqR⟩
  | (p, q) :: (p', q') :: rest, n, b, hn_even, hn4, hb, hchk => by
      intro hS hT
      simp only [checkBootstrapChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hq0⟩, hq1⟩, hp'1⟩, hp'eq⟩, hq'eq⟩, hrest⟩
      have hp'_le : fQ (1 - (1 - p) ^ 2 * (1 - q)) ≤ p' := hp'eq ▸ le_ceilGrid7 _
      have hq'_le : fQ (1 - (1 - q) ^ 2 * (1 - p')) ≤ q' := hq'eq ▸ le_ceilGrid7 _
      have hp'_R : purityUpdate (1 - (1 - (p : ℝ)) ^ 2 * (1 - (q : ℝ))) ≤ (p' : ℝ) := by
        have hcast : ((fQ (1 - (1 - p) ^ 2 * (1 - q)) : ℚ) : ℝ) ≤ (p' : ℝ) := by exact_mod_cast hp'_le
        rw [fQ_cast] at hcast; push_cast at hcast; exact hcast
      have hq'_R : purityUpdate (1 - (1 - (q : ℝ)) ^ 2 * (1 - (p' : ℝ))) ≤ (q' : ℝ) := by
        have hcast : ((fQ (1 - (1 - q) ^ 2 * (1 - p')) : ℚ) : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'_le
        rw [fQ_cast] at hcast; push_cast at hcast; exact hcast
      have hstep := sys.rounded_coupled_update hn_even hn4 hb
        (by exact_mod_cast hp0) (by exact_mod_cast hp1)
        (by exact_mod_cast hq0) (by exact_mod_cast hq1)
        (by exact_mod_cast hp'1) hS hT hp'_R hq'_R
      have h2n_even : Even (2 * n) := ⟨n, by omega⟩
      have hih := bootstrap_chain_propagate sys ((p', q') :: rest) (2 * n) (2 * b)
        h2n_even (by omega) (by linarith) hrest hstep.1 (by rw [show 2 * (2 * n) = 4 * n by omega]; exact hstep.2)
      have hlen : ((p, q) :: (p', q') :: rest).length - 1 = (((p', q') :: rest).length - 1) + 1 := by
        simp
      rw [hlen]
      have hn_eq : 2 * n * 2 ^ (((p', q') :: rest).length - 1) =
          n * 2 ^ ((((p', q') :: rest).length - 1) + 1) := by rw [pow_succ]; ring
      have hb_eq : 2 * b * (2 : ℝ) ^ (((p', q') :: rest).length - 1) =
          b * (2 : ℝ) ^ ((((p', q') :: rest).length - 1) + 1) := by rw [pow_succ]; ring
      rw [hn_eq, hb_eq] at hih
      exact hih

/-- **Generic `r`-Round Physical Spin-1 Uniform Spectral Gap** (eigenvalue & `charpoly.roots` form):
from a passing `checkBootstrapChain` list starting at `(p0, q0)` and seed bounds at `(n0, b0)`,
proves unique ground state and uniform spectral gap `γ_L > Real.log 20 / (b0 * 2^r)` for every
even ring length `L ≥ n0 * 2^r`! -/
theorem spin1_bootstrap_chain_gap {n0 : ℕ} (hn_even : Even n0) (hn4 : 4 ≤ n0)
    {b0 : ℝ} (hb0 : 0 < b0) {p0 q0 : ℚ} (tail : List (ℚ × ℚ))
    (hchain : checkBootstrapChain ((p0, q0) :: tail) = true)
    (D a : ℝ)
    (hS0 : 1 - (spin1SpectralSystem D a).toPuritySystem1D.S n0 b0 ≤ (p0 : ℝ))
    (hT0 : 1 - (spin1SpectralSystem D a).toPuritySystem1D.T (2 * n0) b0 ≤ (q0 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : n0 * 2 ^ tail.length ≤ L) :
    let hH := H_spin1_isHermitian L (by
      have h1 : 1 ≤ 2 ^ tail.length := Nat.one_le_pow _ 2 (by omega)
      nlinarith) D rotI
    ∃ k₀ : Spin1Cfg L,
      (∀ k : Spin1Cfg L, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      (∀ k : Spin1Cfg L, k ≠ k₀ →
        Real.log 20 / (b0 * (2 : ℝ) ^ tail.length) < hH.eigenvalues k - hH.eigenvalues k₀) := by
  have hprop := bootstrap_chain_propagate (spin1SpectralSystem D a).toPuritySystem1D
    ((p0, q0) :: tail) n0 b0 hn_even hn4 hb0 hchain hS0 hT0
  simp only [List.length_cons, Nat.add_sub_cancel] at hprop
  have hpow_ge1 : 1 ≤ 2 ^ tail.length := Nat.one_le_pow _ 2 (by omega)
  have hN_even : Even (n0 * 2 ^ tail.length) := by
    rcases hn_even with ⟨k, rfl⟩; exact ⟨k * 2 ^ tail.length, by ring⟩
  have hN4 : 4 ≤ n0 * 2 ^ tail.length := by nlinarith
  have hB_pos : 0 < b0 * (2 : ℝ) ^ tail.length := by positivity
  have hL3 : 3 ≤ L := by nlinarith
  let sys := spin1SpectralSystem D a
  have hne : (Finset.univ : Finset (Fin (sys.d L))).Nonempty := by
    have hd : 0 < sys.d L := sys.d_pos L hL_even (by omega)
    exact ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ (sys.E L) hne with ⟨k₀, _, hk₀_min⟩
  have hgap := sys.uniform_gap (u₀ := 1 / 100) (C := 5) hN_even hN4 hB_pos
    (by norm_num) (by norm_num)
    (by unfold bootstrapCoeff; norm_num) (by norm_num) (by norm_num)
    hprop.1.le hprop.2.le hL_even hL_ge k₀ (fun k => hk₀_min k (Finset.mem_univ k))
  let hH := H_spin1_isHermitian L hL3 D rotI
  have hE_eq : ∀ k : Fin (sys.d L),
      sys.E L k = hH.eigenvalues ((Fintype.equivFin (Spin1Cfg L)).symm k) := fun k => by
    simp only [sys, spin1SpectralSystem, hL3, dite_true, hH]
  refine ⟨(Fintype.equivFin (Spin1Cfg L)).symm k₀, ?_, ?_⟩
  · intro k
    have hj := hk₀_min (Fintype.equivFin (Spin1Cfg L) k) (Finset.mem_univ _)
    rw [hE_eq k₀, hE_eq (Fintype.equivFin (Spin1Cfg L) k)] at hj
    simpa using hj
  · intro k hne
    have hjne : Fintype.equivFin (Spin1Cfg L) k ≠ k₀ := by
      intro heq
      apply hne
      simpa using congrArg (Fintype.equivFin (Spin1Cfg L)).symm heq
    have hsep' := hgap.2.1 (Fintype.equivFin (Spin1Cfg L) k) hjne
    rw [hE_eq k₀, hE_eq (Fintype.equivFin (Spin1Cfg L) k)] at hsep'
    have h20 : (1 : ℝ) / (5 * (1 / 100 : ℝ)) = 20 := by norm_num
    rw [h20] at hsep'
    simpa using hsep'

/-- Characteristic-polynomial (`charpoly.roots`) corollary of `spin1_bootstrap_chain_gap`. -/
theorem spin1_bootstrap_chain_charpoly_gap {n0 : ℕ} (hn_even : Even n0) (hn4 : 4 ≤ n0)
    {b0 : ℝ} (hb0 : 0 < b0) {p0 q0 : ℚ} (tail : List (ℚ × ℚ))
    (hchain : checkBootstrapChain ((p0, q0) :: tail) = true)
    (D a : ℝ)
    (hS0 : 1 - (spin1SpectralSystem D a).toPuritySystem1D.S n0 b0 ≤ (p0 : ℝ))
    (hT0 : 1 - (spin1SpectralSystem D a).toPuritySystem1D.T (2 * n0) b0 ≤ (q0 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : n0 * 2 ^ tail.length ≤ L) :
    ∃ (E₀ : ℝ) (rest : Multiset ℝ),
      (H_spin1 L (by
        have h1 : 1 ≤ 2 ^ tail.length := Nat.one_le_pow _ 2 (by omega)
        nlinarith) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
      rest.card + 1 = 3 ^ L ∧
      ∀ E ∈ rest, Real.log 20 / (b0 * (2 : ℝ) ^ tail.length) < E - E₀ := by
  rcases spin1_bootstrap_chain_gap hn_even hn4 hb0 tail hchain D a hS0 hT0 hL_even hL_ge with
    ⟨k₀, _, hsep⟩
  have h1 : 1 ≤ 2 ^ tail.length := Nat.one_le_pow _ 2 (by omega)
  let hH := H_spin1_isHermitian L (by nlinarith) D rotI
  refine ⟨hH.eigenvalues k₀, (Finset.univ.erase k₀).val.map hH.eigenvalues, ?_, ?_, ?_⟩
  · rw [charpoly_roots_eq_eigenvalues _ hH]
    have hcons : (Finset.univ : Finset (Spin1Cfg L)).val = k₀ ::ₘ (Finset.univ.erase k₀).val := by
      have := Finset.insert_erase (Finset.mem_univ k₀)
      conv_lhs => rw [← this]
      exact Finset.insert_val_of_notMem (Finset.notMem_erase k₀ _)
    rw [hcons, Multiset.map_cons]
  · simp [Nat.sub_add_cancel (show 1 ≤ 3 ^ L from Nat.one_le_pow L 3 (by omega))]
  · intro E hE
    rw [Multiset.mem_map] at hE
    rcases hE with ⟨k, hk, rfl⟩
    exact hsep k (Finset.mem_erase.mp hk).1

end HaldaneD6Transport.SharpenedTransport
