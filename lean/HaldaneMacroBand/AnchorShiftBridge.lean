import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import HaldaneMacroBand.ConvexTLC
import HaldaneMacroBand.D4IntervalFilter

/-!
# Pure-Kernel Taylor `Real.exp` Canonical Anchor Shift-Rescaling Bridge (`AnchorShiftBridge`)

Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)
Date: 3 December 2026

Eliminates duplicate endpoint hypotheses at interior anchors shared by adjacent chords:
each unique GPU anchor `D_k` carries **exactly one** canonical `AnchorEnclosed D_k a_canon b tbl_canon`
hypothesis, and this module proves `AnchorEnclosed D_k a_target b tbl_target` for any nearby chord
endpoint shift `a_target` purely inside Lean 4's kernel via `decide +kernel` using Mathlib's
exact degree-5 Taylor remainder bound `Real.exp_bound` (`|x| ≤ 1`).
-/

namespace HaldaneMacroBand.AnchorShiftBridge

open scoped BigOperators Matrix Matrix.Norms.Operator
open Matrix PurityBootstrap.Spin1Hamiltonian
open HaldaneMacroBand.ConvexTLC HaldaneMacroBand.D4IntervalFilter

/-! ## Section 1: Exact `Z_V_spin1` Shift Scaling & Nonnegativity -/

private lemma hermitian_exp_eq_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
    NormedSpace.exp A = U * Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * Uᵀ := by
  intro U
  have hU_mul : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUT_mul : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have h := hA.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using h
  let uUnit : (Matrix ι ι ℝ)ˣ := ⟨U, Uᵀ, hU_mul, hUT_mul⟩
  have h1 : A = (uUnit : Matrix ι ι ℝ) * Matrix.diagonal hA.eigenvalues * (↑uUnit⁻¹ : Matrix ι ι ℝ) := hspec
  conv_lhs => rw [h1]
  rw [Matrix.exp_units_conj, Matrix.exp_diagonal]
  congr 2; ext i j
  simp [Matrix.diagonal_apply, Real.exp_eq_exp_ℝ]

lemma Z_V_spin1_shift_add (n : ℕ) (hn : 3 ≤ n) (D a₁ a₂ : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    Z_V_spin1 n hn D a₂ g b = Real.exp (-b * (n : ℝ) * (a₂ - a₁)) * Z_V_spin1 n hn D a₁ g b := by
  unfold Z_V_spin1
  let A : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ := (-b) • H_spin1_shifted n hn D a₁ g
  let c : ℝ := -b * (n : ℝ) * (a₂ - a₁)
  have hA : A.IsHermitian := by
    have hH := H_spin1_shifted_isHermitian n hn D a₁ g
    simpa [A, Matrix.IsHermitian, Matrix.conjTranspose_smul] using congrArg ((-b) • ·) hH
  have hH : (-b) • H_spin1_shifted n hn D a₂ g = A + c • (1 : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ) := by
    dsimp only [A, c]
    unfold H_spin1_shifted
    ext σ τ
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  let U : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ := hA.eigenvectorUnitary
  have hU_mul : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUT_mul : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have h := hA.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using h
  let uUnit : (Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ)ˣ := ⟨U, Uᵀ, hU_mul, hUT_mul⟩
  have hAc : A + c • (1 : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ) =
      (uUnit : Matrix _ _ ℝ) * Matrix.diagonal (fun i => hA.eigenvalues i + c) * (↑uUnit⁻¹ : Matrix _ _ ℝ) := by
    have h1 : (1 : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ) = U * (1 : Matrix _ _ ℝ) * Uᵀ := by
      rw [Matrix.mul_one, hU_mul]
    have hd : Matrix.diagonal hA.eigenvalues + c • (1 : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ) =
        Matrix.diagonal (fun i => hA.eigenvalues i + c) := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> ring
    calc A + c • (1 : Matrix _ _ ℝ)
        = U * Matrix.diagonal hA.eigenvalues * Uᵀ + c • (U * 1 * Uᵀ) := by rw [← hspec, ← h1]
      _ = U * (Matrix.diagonal hA.eigenvalues + c • 1) * Uᵀ := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * Matrix.diagonal (fun i => hA.eigenvalues i + c) * Uᵀ := by rw [hd]
  have hexp_Ac : NormedSpace.exp (A + c • (1 : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ)) =
      Real.exp c • NormedSpace.exp A := by
    rw [hAc, Matrix.exp_units_conj, Matrix.exp_diagonal, hermitian_exp_eq_conj hA]
    have hd : Matrix.diagonal (NormedSpace.exp (fun i => hA.eigenvalues i + c)) =
        Real.exp c • Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) := by
      ext i j
      simp [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, ← Real.exp_eq_exp_ℝ,
        Real.exp_add, mul_comm]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [hH, hexp_Ac, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

lemma Z_V_spin1_nonneg (n : ℕ) (hn : 3 ≤ n) (D a : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    0 ≤ Z_V_spin1 n hn D a g b := by
  unfold Z_V_spin1
  let A : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ := (-b) • H_spin1_shifted n hn D a g
  have hA : A.IsHermitian := by
    have hH := H_spin1_shifted_isHermitian n hn D a g
    simpa [A, Matrix.IsHermitian, Matrix.conjTranspose_smul] using congrArg ((-b) • ·) hH
  let U : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ := hA.eigenvectorUnitary
  have htr : Matrix.trace (NormedSpace.exp A * V_aniso n) =
      ∑ i : Spin1Cfg n, Real.exp (hA.eigenvalues i) * (Uᵀ * V_aniso n * U) i i := by
    rw [hermitian_exp_eq_conj hA]
    calc Matrix.trace (U * Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * Uᵀ * V_aniso n)
        = Matrix.trace (U * (Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * (Uᵀ * V_aniso n))) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * (Uᵀ * V_aniso n)) * U) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * (Uᵀ * V_aniso n * U)) := by
            simp only [Matrix.mul_assoc]
      _ = ∑ i : Spin1Cfg n, Real.exp (hA.eigenvalues i) * (Uᵀ * V_aniso n * U) i i := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  change 0 ≤ Matrix.trace (NormedSpace.exp A * V_aniso n)
  rw [htr]
  refine Finset.sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le ?_
  have hrew : (Uᵀ * V_aniso n * U) k k = dotProduct (fun σ => U σ k) (V_aniso n *ᵥ (fun σ => U σ k)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
  rw [hrew]
  exact (V_aniso_quad_bounds n (fun σ => U σ k)).1

/-! ## Section 2: Pure-Kernel Degree-5 Rational Taylor Bracket for `Real.exp x` (`|x| ≤ 1`) -/

/-- Exact rational degree-5 Taylor polynomial `∑_{k=0}^5 x^k / k!`. -/
def expTaylor5Q (x : ℚ) : ℚ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120

/-- Exact rational degree-5 Taylor remainder bound `|x|^6 * (7 / 4320)` matching `Real.exp_bound` (`n = 6`). -/
def expTaylor5ErrQ (x : ℚ) : ℚ :=
  |x| ^ 6 * (7 / 4320)

lemma exp_in_taylor5_bracket (x : ℚ) (hx : |x| ≤ 1) :
    ((expTaylor5Q x - expTaylor5ErrQ x : ℚ) : ℝ) ≤ Real.exp (x : ℝ) ∧
      Real.exp (x : ℝ) ≤ ((expTaylor5Q x + expTaylor5ErrQ x : ℚ) : ℝ) := by
  have hxR : |(x : ℝ)| ≤ 1 := by exact_mod_cast hx
  have hb := Real.exp_bound (x := (x : ℝ)) hxR (n := 6) (by omega)
  have hsum : (∑ m ∈ Finset.range 6, (x : ℝ) ^ m / (m.factorial : ℝ)) = (expTaylor5Q x : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, expTaylor5Q]
    push_cast
    ring
  have herr : |(x : ℝ)| ^ 6 * ((6 + 1 : ℕ) / ((6 : ℕ).factorial * (6 : ℕ))) = (expTaylor5ErrQ x : ℝ) := by
    simp only [expTaylor5ErrQ, Nat.factorial]
    push_cast
    ring
  rw [hsum, herr, abs_le] at hb
  push_cast
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-! ## Section 3: Pure-Kernel Boolean Checker & Soundness Theorem -/

/-- Pure-kernel Boolean check that `tbl_tgt` encloses the shift-rescaled `tbl_src` from `a_src` to `a_tgt`. -/
def checkShiftRescale (a_src a_tgt : ℚ) (b : ℕ) (tbl_src tbl_tgt : AnchorTable) : Bool :=
  (List.range 11).all fun i =>
    let n : ℕ := i + 4
    let x : ℚ := -((b : ℚ) * (n : ℚ) * (a_tgt - a_src))
    let loE : ℚ := expTaylor5Q x - expTaylor5ErrQ x
    let hiE : ℚ := expTaylor5Q x + expTaylor5ErrQ x
    decide (|x| ≤ 1) && decide (0 ≤ loE) &&
    ([0, 1, 2, 3] : List (Fin 4)).all fun g =>
      let es := getEntry tbl_src n g
      let et := getEntry tbl_tgt n g
      decide (0 ≤ es.zLo) && decide (0 ≤ es.vLo) &&
      decide (et.zLo ≤ loE * es.zLo) && decide (hiE * es.zHi ≤ et.zHi) &&
      decide (et.vLo ≤ loE * es.vLo) && decide (hiE * es.vHi ≤ et.vHi)

/-- **Pure-Kernel Canonical Anchor Shift-Rescaling Theorem**:
from ONE canonical `AnchorEnclosed D a_src b tbl_src` and `checkShiftRescale a_src a_tgt b tbl_src tbl_tgt = true`,
proves `AnchorEnclosed D a_tgt b tbl_tgt` with zero extra hypotheses or axioms! -/
theorem anchorEnclosed_of_shift_rescale (D a_src a_tgt : ℚ) (b : ℕ)
    (tbl_src tbl_tgt : AnchorTable)
    (hsrc : AnchorEnclosed D a_src b tbl_src)
    (hchk : checkShiftRescale a_src a_tgt b tbl_src tbl_tgt = true) :
    AnchorEnclosed D a_tgt b tbl_tgt := by
  intro n hn4 hn14 g
  have hi_mem : n - 4 ∈ List.range 11 := List.mem_range.mpr (by omega)
  unfold checkShiftRescale at hchk
  rw [List.all_eq_true] at hchk
  have hn_chk := hchk (n - 4) hi_mem
  have hne : n - 4 + 4 = n := by omega
  rw [hne] at hn_chk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn_chk
  rcases hn_chk with ⟨⟨hx1, hloE_nn⟩, hg_all⟩
  have hg_mem : g ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases g <;> decide
  have hg_chk := hg_all g hg_mem
  rcases hg_chk with ⟨⟨⟨⟨⟨hzLo_nn, hvLo_nn⟩, htzLo⟩, htzHi⟩, htvLo⟩, htvHi⟩
  set xQ : ℚ := -((b : ℚ) * (n : ℚ) * (a_tgt - a_src))
  have hxR : (xQ : ℝ) = -(b : ℝ) * (n : ℝ) * ((a_tgt : ℝ) - (a_src : ℝ)) := by
    dsimp [xQ]; push_cast; ring
  have hbr := exp_in_taylor5_bracket xQ hx1
  rw [hxR] at hbr
  have hE := hsrc n hn4 hn14 g
  have hZ_eq := Z_spin1_shift_add n (by omega) (D : ℝ) (a_src : ℝ) (a_tgt : ℝ) (seamMat g) (b : ℝ)
  have hV_eq := Z_V_spin1_shift_add n (by omega) (D : ℝ) (a_src : ℝ) (a_tgt : ℝ) (seamMat g) (b : ℝ)
  have hZ_pos : 0 ≤ Z_spin1 n (by omega) (D : ℝ) (a_src : ℝ) (seamMat g) (b : ℝ) :=
    (Z_spin1_pos n (by omega) (D : ℝ) (a_src : ℝ) (seamMat g) (b : ℝ)).le
  have hV_nn : 0 ≤ Z_V_spin1 n (by omega) (D : ℝ) (a_src : ℝ) (seamMat g) (b : ℝ) :=
    Z_V_spin1_nonneg n (by omega) (D : ℝ) (a_src : ℝ) (seamMat g) (b : ℝ)
  have hexp_pos : 0 ≤ Real.exp (-(b : ℝ) * (n : ℝ) * ((a_tgt : ℝ) - (a_src : ℝ))) := (Real.exp_pos _).le
  set loER : ℝ := ((expTaylor5Q xQ - expTaylor5ErrQ xQ : ℚ) : ℝ)
  set hiER : ℝ := ((expTaylor5Q xQ + expTaylor5ErrQ xQ : ℚ) : ℝ)
  have hloER_nn : 0 ≤ loER := by dsimp only [loER]; exact_mod_cast hloE_nn
  have hzLoR_nn : 0 ≤ ((getEntry tbl_src n g).zLo : ℝ) := by exact_mod_cast hzLo_nn
  have hvLoR_nn : 0 ≤ ((getEntry tbl_src n g).vLo : ℝ) := by exact_mod_cast hvLo_nn
  have htzLoR : ((getEntry tbl_tgt n g).zLo : ℝ) ≤ loER * ((getEntry tbl_src n g).zLo : ℝ) := by
    dsimp only [loER]; exact_mod_cast htzLo
  have htzHiR : hiER * ((getEntry tbl_src n g).zHi : ℝ) ≤ ((getEntry tbl_tgt n g).zHi : ℝ) := by
    dsimp only [hiER]; exact_mod_cast htzHi
  have htvLoR : ((getEntry tbl_tgt n g).vLo : ℝ) ≤ loER * ((getEntry tbl_src n g).vLo : ℝ) := by
    dsimp only [loER]; exact_mod_cast htvLo
  have htvHiR : hiER * ((getEntry tbl_src n g).vHi : ℝ) ≤ ((getEntry tbl_tgt n g).vHi : ℝ) := by
    dsimp only [hiER]; exact_mod_cast htvHi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hZ_eq]
    exact htzLoR.trans (mul_le_mul hbr.1 hE.1 hzLoR_nn hexp_pos)
  · rw [hZ_eq]
    exact (mul_le_mul hbr.2 hE.2.1 hZ_pos (hloER_nn.trans (hbr.1.trans hbr.2))).trans htzHiR
  · rw [hV_eq]
    exact htvLoR.trans (mul_le_mul hbr.1 hE.2.2.1 hvLoR_nn hexp_pos)
  · rw [hV_eq]
    exact (mul_le_mul hbr.2 hE.2.2.2 hV_nn (hloER_nn.trans (hbr.1.trans hbr.2))).trans htvHiR

end HaldaneMacroBand.AnchorShiftBridge
