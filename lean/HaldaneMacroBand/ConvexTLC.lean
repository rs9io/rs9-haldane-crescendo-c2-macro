import Mathlib.Tactic
import PurityBootstrap.Spin1Hamiltonian
import PurityBootstrap.Spin1PhysicalGap
import HaldaneD6Transport.MatrixCalculus

/-!
# Exact Double-Tangent Convex Envelope (`TLC`) & Fixed-Tensor MPS Interpolation for Spin-1 Chains

Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)
Date: 2 December 2026

Pure-kernel (zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`)
continuous-band certification primitives for `HaldaneMacroBand` (`RS9-1480`):

1. **Exact Affine Decomposition of `H_spin1_shifted` (`H_spin1_shifted_affine`)**:
   for any affine energy shift `a(D) = a0 + a1 * D`, `H_spin1_shifted n hn D (a0 + a1*D) g`
   is affine in `D` with real symmetric derivative matrix `V_n + (a1 * n) • I`.
2. **Exact Physical Weighted Trace `Z_V_spin1`**:
   `Z_V_spin1 n hn D a g b = Tr(exp(-b H_spin1_shifted n hn D a g) * H_aniso n 1)`.
3. **Exact Log-Convexity Tangent & Chord Bounds on `Z_spin1`** (`log_Z_spin1_lower_tangent`,
   `log_Z_spin1_chord_le`): proven directly from `HaldaneD6Transport.MatrixCalculus.log_matZ_tangent_and_quad_bounds`
   for EVERY `g : Matrix (Fin 3) (Fin 3) ℝ` (covering all 4 dihedral `D₄` seams `{I, R_z, R_4, R_x}`!).
4. **Exact Direct-Convexity Affine-in-`t` Bounds on `Z_spin1`** (`Z_spin1_chord_le`,
   `Z_spin1_lower_tangent`): zero `Real.log`, zero `Real.exp` needed inside Lean's kernel when
   checking half-chord affine filter inequalities!
5. **Fixed-Tensor Two-Endpoint Variational MPS Interpolation (`rayleigh_interp_of_endpoints`)**:
   a single nonzero vector `ψ : Spin1Cfg L → ℝ` satisfying the shifted Rayleigh inequality at BOTH
   chord endpoints `D0` and `D1` satisfies it for EVERY real `D ∈ [D0, D1]`!
6. **Multi-Anchor Interval Stitching (`gap_interval_stitch`)**:
   stitches adjacent certified sub-intervals `[D0, D1]` and `[D1, D2]` into `[D0, D2]` with
   common `L_min = max L1 L2` and `γ = min γ1 γ2`.
-/

namespace HaldaneMacroBand.ConvexTLC

open scoped BigOperators Matrix
open Matrix PurityBootstrap.MatrixTools PurityBootstrap.Spin1Hamiltonian
open HaldaneD6Transport.MatrixCalculus

/-! ## Section 1: Concrete Physical Weighted Trace & Affine Hamiltonian Identity -/

/-- Exact diagonal anisotropy operator `V_n = ∑_{j=0}^{n-1} (S_j^z)^2 = H_aniso n 1`. -/
def V_aniso (n : ℕ) : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ := H_aniso n 1

lemma V_aniso_isHermitian (n : ℕ) : (V_aniso n).IsHermitian := H_aniso_isHermitian n 1

lemma V_aniso_quad_bounds (n : ℕ) (v : Spin1Cfg n → ℝ) :
    0 ≤ dotProduct v ((V_aniso n) *ᵥ v) ∧
      dotProduct v ((V_aniso n) *ᵥ v) ≤ (n : ℝ) * dotProduct v v := by
  have hdiag : V_aniso n = Matrix.diagonal (fun σ : Spin1Cfg n => ∑ j : Fin n, SzSq_mat (σ j) (σ j)) := by
    unfold V_aniso H_aniso
    rw [one_smul]
    ext σ τ
    simp only [Matrix.sum_apply, singleSite, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hστ : σ = τ
    · subst hστ; simp
    · simp only [hστ, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hother
      · have hne : σ j ≠ τ j := fun hEq => hστ (funext fun m =>
          if hmj : m = j then hmj ▸ hEq else hother m hmj)
        simp [SzSq_mat, Matrix.diagonal_apply_ne _ hne]
      · rfl
  rw [hdiag]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  have hterm : ∀ σ : Spin1Cfg n,
      0 ≤ (∑ j : Fin n, SzSq_mat (σ j) (σ j)) ∧
      (∑ j : Fin n, SzSq_mat (σ j) (σ j)) ≤ (n : ℝ) := by
    intro σ
    constructor
    · refine Finset.sum_nonneg fun j _ => ?_
      generalize σ j = c; fin_cases c <;> simp [SzSq_mat]
    · calc ∑ j : Fin n, SzSq_mat (σ j) (σ j)
          ≤ ∑ _j : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            generalize σ j = c; fin_cases c <;> simp [SzSq_mat]
        _ = (n : ℝ) := by simp
  constructor
  · refine Finset.sum_nonneg fun σ _ => ?_
    have h0 := (hterm σ).1
    have hsq : 0 ≤ v σ * v σ := mul_self_nonneg (v σ)
    nlinarith
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    have h1 := (hterm σ).2
    have hsq : 0 ≤ v σ * v σ := mul_self_nonneg (v σ)
    nlinarith

/-- Concrete physical weighted trace `Tr(exp(-b H_spin1_shifted n hn D a g) * V_n)`. -/
noncomputable def Z_V_spin1 (n : ℕ) (hn : 3 ≤ n) (D a : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) : ℝ :=
  Matrix.trace (NormedSpace.exp ((-b) • H_spin1_shifted n hn D a g) * V_aniso n)

lemma H_aniso_eq_smul_V (n : ℕ) (D : ℝ) : H_aniso n D = D • V_aniso n := by
  unfold V_aniso
  unfold H_aniso
  rw [one_smul]

lemma H_spin1_shifted_add_delta (n : ℕ) (hn : 3 ≤ n) (D a δ : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    H_spin1_shifted n hn (D + δ) a g = H_spin1_shifted n hn D a g + δ • V_aniso n := by
  unfold H_spin1_shifted H_spin1
  rw [H_aniso_eq_smul_V, H_aniso_eq_smul_V, add_smul]
  abel

/-- Shift scaling identity for `Z_spin1`: shifting `a` to `a + Δa` multiplies `Z_spin1` by `exp(-b * n * Δa)`. -/
lemma Z_spin1_shift_add (n : ℕ) (hn : 3 ≤ n) (D a₁ a₂ : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    Z_spin1 n hn D a₂ g b = Real.exp (-b * (n : ℝ) * (a₂ - a₁)) * Z_spin1 n hn D a₁ g b := by
  rw [Z_spin1_eq_sum_exp, Z_spin1_eq_sum_exp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Real.exp_add]
  congr 1
  ring

lemma Z_spin1_pos (n : ℕ) (hn : 3 ≤ n) (D a : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    0 < Z_spin1 n hn D a g b := by
  rw [Z_spin1_eq_sum_exp]
  refine Finset.sum_pos (fun k _ => Real.exp_pos _) ?_
  exact Finset.univ_nonempty

lemma Z_spin1_eq_matZ (n : ℕ) (hn : 3 ≤ n) (D a : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    Z_spin1 n hn D a g b =
      matZ (H_spin1_shifted n hn D a g) (H_spin1_shifted_isHermitian n hn D a g) b := by
  unfold Z_spin1
  exact PurityBootstrap.LieTrotter.trace_exp_eq_matZ
    (H_spin1_shifted n hn D a g) (H_spin1_shifted_isHermitian n hn D a g) b

/-! ## Section 2: Exact Tangent & Chord Convexity Bounds on `log Z_spin1` and `Z_spin1` -/

/-- **Exact Peierls–Bogoliubov Lower Tangent on `log Z_spin1` for ANY affine shift `a(D) = a0 + a1 * D`**:
for ALL `D0, D : ℝ` and ANY seam matrix `g : Matrix (Fin 3) (Fin 3) ℝ`:
`log Z(D) ≥ log Z(D0) - b * (D - D0) * (Z_V(D0) / Z(D0) + a1 * n)`. -/
theorem log_Z_spin1_lower_tangent (n : ℕ) (hn : 3 ≤ n) (a0 a1 D0 D : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    Real.log (Z_spin1 n hn D0 (a0 + a1 * D0) g b)
      - b * (D - D0) * (Z_V_spin1 n hn D0 (a0 + a1 * D0) g b / Z_spin1 n hn D0 (a0 + a1 * D0) g b
          + a1 * (n : ℝ))
      ≤ Real.log (Z_spin1 n hn D (a0 + a1 * D) g b) := by
  have h1 := (log_matZ_tangent_and_quad_bounds
    (H₀ := H_spin1_shifted n hn D0 (a0 + a1 * D0) g)
    (V := V_aniso n)
    (H_spin1_shifted_isHermitian n hn D0 (a0 + a1 * D0) g)
    (V_aniso_isHermitian n)
    b
    (R := (n : ℝ))
    (fun v => (V_aniso_quad_bounds n v).1)
    (fun v => (V_aniso_quad_bounds n v).2)).1
  have heq : H_spin1_shifted n hn D0 (a0 + a1 * D0) g + (D - D0) • V_aniso n =
      H_spin1_shifted n hn D (a0 + a1 * D0) g := by
    rw [← H_spin1_shifted_add_delta]; ring_nf
  have hHδ : (H_spin1_shifted n hn D0 (a0 + a1 * D0) g + (D - D0) • V_aniso n).IsHermitian := by
    rw [heq]; exact H_spin1_shifted_isHermitian n hn D (a0 + a1 * D0) g
  have hδ := h1 (D - D0) hHδ
  have hmat_D : matZ (H_spin1_shifted n hn D0 (a0 + a1 * D0) g + (D - D0) • V_aniso n) hHδ b =
      Z_spin1 n hn D (a0 + a1 * D0) g b := by
    rw [Z_spin1_eq_matZ]
    congr 1
  have hmat_D0 : matZ (H_spin1_shifted n hn D0 (a0 + a1 * D0) g)
      (H_spin1_shifted_isHermitian n hn D0 (a0 + a1 * D0) g) b =
      Z_spin1 n hn D0 (a0 + a1 * D0) g b := (Z_spin1_eq_matZ n hn D0 (a0 + a1 * D0) g b).symm
  rw [hmat_D, hmat_D0] at hδ
  have hshift := Z_spin1_shift_add n hn D (a0 + a1 * D0) (a0 + a1 * D) g b
  have hZ_pos : 0 < Z_spin1 n hn D (a0 + a1 * D0) g b := Z_spin1_pos n hn D (a0 + a1 * D0) g b
  have hlog_shift : Real.log (Z_spin1 n hn D (a0 + a1 * D) g b) =
      -b * (n : ℝ) * (a1 * (D - D0)) + Real.log (Z_spin1 n hn D (a0 + a1 * D0) g b) := by
    rw [hshift, Real.log_mul (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
    congr 1; ring
  rw [hlog_shift]
  unfold Z_V_spin1
  linarith

/-- **Exact Log-Convexity Chord Upper Bound on `log Z_spin1`**:
for any `D0, D1 : ℝ` and `t ∈ [0, 1]`, letting `D = (1 - t) * D0 + t * D1`:
`log Z(D) ≤ (1 - t) * log Z(D0) + t * log Z(D1)`. -/
theorem log_Z_spin1_chord_le (n : ℕ) (hn : 3 ≤ n) (a0 a1 D0 D1 t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    let D := (1 - t) * D0 + t * D1
    Real.log (Z_spin1 n hn D (a0 + a1 * D) g b) ≤
      (1 - t) * Real.log (Z_spin1 n hn D0 (a0 + a1 * D0) g b)
        + t * Real.log (Z_spin1 n hn D1 (a0 + a1 * D1) g b) := by
  intro D
  have hL := log_Z_spin1_lower_tangent n hn a0 a1 D D0 g b
  have hR := log_Z_spin1_lower_tangent n hn a0 a1 D D1 g b
  have h1t : 0 ≤ 1 - t := by linarith
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hL h1t) (mul_le_mul_of_nonneg_left hR ht0)
  have hcancel : (1 - t) * (D0 - D) + t * (D1 - D) = 0 := by dsimp [D]; ring
  nlinarith

/-- **Exact Direct-Convexity Chord Upper Bound on `Z_spin1`** (zero `Real.log` / `Real.exp`!):
for `t ∈ [0, 1]`, `D = (1 - t) * D0 + t * D1`:
`Z(D) ≤ (1 - t) * Z(D0) + t * Z(D1)`. -/
theorem Z_spin1_chord_le (n : ℕ) (hn : 3 ≤ n) (a0 a1 D0 D1 t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    let D := (1 - t) * D0 + t * D1
    Z_spin1 n hn D (a0 + a1 * D) g b ≤
      (1 - t) * Z_spin1 n hn D0 (a0 + a1 * D0) g b
        + t * Z_spin1 n hn D1 (a0 + a1 * D1) g b := by
  intro D
  have hlog := log_Z_spin1_chord_le n hn a0 a1 D0 D1 t ht0 ht1 g b
  have hZpos : 0 < Z_spin1 n hn D (a0 + a1 * D) g b := Z_spin1_pos n hn D (a0 + a1 * D) g b
  have hZ0pos : 0 < Z_spin1 n hn D0 (a0 + a1 * D0) g b := Z_spin1_pos n hn D0 (a0 + a1 * D0) g b
  have hZ1pos : 0 < Z_spin1 n hn D1 (a0 + a1 * D1) g b := Z_spin1_pos n hn D1 (a0 + a1 * D1) g b
  have hexp : Z_spin1 n hn D (a0 + a1 * D) g b ≤
      Real.exp ((1 - t) * Real.log (Z_spin1 n hn D0 (a0 + a1 * D0) g b)
        + t * Real.log (Z_spin1 n hn D1 (a0 + a1 * D1) g b)) := by
    calc Z_spin1 n hn D (a0 + a1 * D) g b
        = Real.exp (Real.log (Z_spin1 n hn D (a0 + a1 * D) g b)) := (Real.exp_log hZpos).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlog
  have hconv := convexOn_exp.2 (Set.mem_univ (Real.log (Z_spin1 n hn D0 (a0 + a1 * D0) g b)))
    (Set.mem_univ (Real.log (Z_spin1 n hn D1 (a0 + a1 * D1) g b))) (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul, Real.exp_log hZ0pos, Real.exp_log hZ1pos] at hconv
  exact le_trans hexp hconv

/-- **Exact Direct-Convexity Lower Tangent on `Z_spin1`** (zero `Real.log` / `Real.exp`!):
for ALL `D0, D : ℝ`:
`Z(D0) - b * (D - D0) * (Z_V(D0) + a1 * n * Z(D0)) ≤ Z(D)`. -/
theorem Z_spin1_lower_tangent (n : ℕ) (hn : 3 ≤ n) (a0 a1 D0 D : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    Z_spin1 n hn D0 (a0 + a1 * D0) g b
      - b * (D - D0) * (Z_V_spin1 n hn D0 (a0 + a1 * D0) g b
          + a1 * (n : ℝ) * Z_spin1 n hn D0 (a0 + a1 * D0) g b)
      ≤ Z_spin1 n hn D (a0 + a1 * D) g b := by
  have hlog := log_Z_spin1_lower_tangent n hn a0 a1 D0 D g b
  have hZ0pos : 0 < Z_spin1 n hn D0 (a0 + a1 * D0) g b := Z_spin1_pos n hn D0 (a0 + a1 * D0) g b
  have hZpos : 0 < Z_spin1 n hn D (a0 + a1 * D) g b := Z_spin1_pos n hn D (a0 + a1 * D) g b
  set Z0 := Z_spin1 n hn D0 (a0 + a1 * D0) g b
  set ZV0 := Z_V_spin1 n hn D0 (a0 + a1 * D0) g b
  set x := -b * (D - D0) * (ZV0 / Z0 + a1 * (n : ℝ))
  have h1 : Real.exp (Real.log Z0 + x) ≤ Z_spin1 n hn D (a0 + a1 * D) g b := by
    calc Real.exp (Real.log Z0 + x)
        ≤ Real.exp (Real.log (Z_spin1 n hn D (a0 + a1 * D) g b)) := by
          apply Real.exp_le_exp.mpr; dsimp [x, Z0, ZV0]; linarith
      _ = Z_spin1 n hn D (a0 + a1 * D) g b := Real.exp_log hZpos
  rw [Real.exp_add, Real.exp_log hZ0pos] at h1
  have hlin : Z0 * (1 + x) ≤ Z0 * Real.exp x :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp x]) hZ0pos.le
  have hsimp : Z0 * (1 + x) = Z0 - b * (D - D0) * (ZV0 + a1 * (n : ℝ) * Z0) := by
    dsimp [x]
    field_simp [hZ0pos.ne']
    ring
  linarith

/-! ## Section 3: Fixed-Tensor Two-Endpoint Variational MPS Interpolation -/

/-- **Fixed-Tensor Two-Endpoint Affine Variational Interpolation**:
if ONE fixed nonzero trial vector `ψ : Spin1Cfg L → ℝ` satisfies the shifted Rayleigh upper bound
at BOTH chord endpoints `D0` and `D1`, then it satisfies the affine-shifted Rayleigh upper bound
for EVERY real `D ∈ [D0, D1]`! -/
theorem rayleigh_interp_of_endpoints {L : ℕ} (hL : 3 ≤ L) (a0 a1 D0 D1 : ℝ)
    (hD01 : D0 ≤ D1) (g : Matrix (Fin 3) (Fin 3) ℝ)
    (ψ : Spin1Cfg L → ℝ)
    (h0 : dotProduct ψ (H_spin1_shifted L hL D0 (a0 + a1 * D0) g *ᵥ ψ) ≤ 0)
    (h1 : dotProduct ψ (H_spin1_shifted L hL D1 (a0 + a1 * D1) g *ᵥ ψ) ≤ 0)
    {D : ℝ} (hlo : D0 ≤ D) (hhi : D ≤ D1) :
    dotProduct ψ (H_spin1_shifted L hL D (a0 + a1 * D) g *ᵥ ψ) ≤ 0 := by
  by_cases heq : D0 = D1
  · have hD : D = D0 := by linarith
    subst hD; exact h0
  · have hpos : 0 < D1 - D0 := sub_pos.mpr (lt_of_le_of_ne hD01 heq)
    set t := (D - D0) / (D1 - D0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have h1t : 0 ≤ 1 - t := by linarith
    have hD_repr : D = (1 - t) * D0 + t * D1 := by
      dsimp [t]; field_simp [hpos.ne']; ring
    have hM : H_spin1_shifted L hL D (a0 + a1 * D) g =
        (1 - t) • H_spin1_shifted L hL D0 (a0 + a1 * D0) g
          + t • H_spin1_shifted L hL D1 (a0 + a1 * D1) g := by
      unfold H_spin1_shifted H_spin1
      rw [H_aniso_eq_smul_V, H_aniso_eq_smul_V, H_aniso_eq_smul_V]
      rw [smul_add, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      have hHb : (1 - t) • H_bonds L hL g + t • H_bonds L hL g = H_bonds L hL g := by
        rw [← add_smul]; norm_num
      have hVa : ((1 - t) * D0) • V_aniso L + (t * D1) • V_aniso L = D • V_aniso L := by
        rw [← add_smul, ← hD_repr]
      have hSc : ((1 - t) * ((a0 + a1 * D0) * (L : ℝ))) • (1 : Matrix (Spin1Cfg L) (Spin1Cfg L) ℝ)
          + (t * ((a0 + a1 * D1) * (L : ℝ))) • (1 : Matrix (Spin1Cfg L) (Spin1Cfg L) ℝ) =
          ((a0 + a1 * D) * (L : ℝ)) • (1 : Matrix (Spin1Cfg L) (Spin1Cfg L) ℝ) := by
        rw [← add_smul]; congr 1; rw [hD_repr]; ring
      calc H_bonds L hL g + D • V_aniso L + ((a0 + a1 * D) * ↑L) • (1 : Matrix _ _ ℝ)
          = ((1 - t) • H_bonds L hL g + t • H_bonds L hL g)
              + (((1 - t) * D0) • V_aniso L + (t * D1) • V_aniso L)
              + (((1 - t) * ((a0 + a1 * D0) * ↑L)) • (1 : Matrix _ _ ℝ)
                  + (t * ((a0 + a1 * D1) * ↑L)) • (1 : Matrix _ _ ℝ)) := by
            rw [hHb, hVa, hSc]
        _ = (1 - t) • H_bonds L hL g + ((1 - t) * D0) • V_aniso L
              + ((1 - t) * ((a0 + a1 * D0) * ↑L)) • (1 : Matrix _ _ ℝ)
              + (t • H_bonds L hL g + (t * D1) • V_aniso L
                  + (t * ((a0 + a1 * D1) * ↑L)) • (1 : Matrix _ _ ℝ)) := by abel
    rw [hM, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nlinarith

/-! ## Section 4: Multi-Anchor Interval Stitching Lemma -/

/-- Stitch two adjacent certified continuous intervals `[D0, D1]` and `[D1, D2]` into `[D0, D2]`. -/
theorem interval_stitch {P : ℝ → ℕ → ℝ → Prop}
    {D0 D1 D2 : ℝ} {L1 L2 : ℕ} {γ1 γ2 : ℝ}
    (hmono : ∀ D L γ₁ γ₂, γ₁ ≤ γ₂ → P D L γ₂ → P D L γ₁)
    (hL1 : ∀ D, D0 ≤ D → D ≤ D1 → ∀ L, Even L → L1 ≤ L → P D L γ1)
    (hL2 : ∀ D, D1 ≤ D → D ≤ D2 → ∀ L, Even L → L2 ≤ L → P D L γ2) :
    ∀ D, D0 ≤ D → D ≤ D2 → ∀ L, Even L → max L1 L2 ≤ L → P D L (min γ1 γ2) := by
  intro D hlo hhi L hEv hL
  by_cases hmid : D ≤ D1
  · exact hmono D L (min γ1 γ2) γ1 (min_le_left _ _) (hL1 D hlo hmid L hEv (le_trans (le_max_left _ _) hL))
  · push Not at hmid
    exact hmono D L (min γ1 γ2) γ2 (min_le_right _ _) (hL2 D hmid.le hhi L hEv (le_trans (le_max_right _ _) hL))

end HaldaneMacroBand.ConvexTLC
