import PurityBootstrap.MatrixTools
import PurityBootstrap.LieTrotter
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Finite-Dimensional Matrix Spectral & Log-Partition Calculus

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
Date: 1 December 2026

Pure-kernel (zero `sorry`, zero `native_decide`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`) finite-dimensional matrix theorems closing
the analytical bridge for Sharpened Purity Transport (`RS9-1420`):

1. **Ascending Eigenvalues & Weyl Monotonicity (`weyl_ascEigs_le`, `weyl_gap_loss`)**:
   elementary subspace dimension-intersection proof that `A ⪯ B ⇒ λ_k↑(A) ≤ λ_k↑(B)` for
   all real symmetric matrices `A, B` (including repeated eigenvalues and crossings), yielding
   the exact one-sided Weyl excited-gap bound `(E'_k - E'_0) ≥ (E_k - E_0) - (c_hi - c_lo)`.
2. **Matrix Exponential Directional Derivative (`hasDerivAt_exp_add_smul`)** and
   **Log-Partition Function Derivatives (`hasDerivAt_trace_exp_add_smul`,
   `hasDerivAt_trace_exp_mul`)** via `HasFDerivAt.pow'` and `hasDerivAt_tsum_of_isPreconnected`.
3. **Exact Divided-Difference Hessian Identity (`trace_exp_hessian_eq_sum_expDivDiff`)** and
   scalar bounds `0 < φ(x, y) ≤ (e^x + e^y) / 2`, simultaneously proving:
   - **Global Convexity / Peierls–Bogoliubov Lower Tangent (`log_matZ_lower_tangent`)**, and
   - **Global Curvature / Quadratic Upper Bound (`log_matZ_quad_upper`)**:
     for `0 ⪯ V ⪯ R • I`, `g''(t) ≤ b^2 R^2 / 4` everywhere on `ℝ`, hence
     `log Z(H₀ + δ V, b) ≤ log Z(H₀, b) - b δ μ + (b^2 R^2 / 8) δ^2` for ALL `δ ∈ ℝ`!
4. **12-Term Pure-Rational Exponential Bracket (`expLower12`, `expUpper12`)**:
   directly bridges rational `decide +kernel` checks to real `√(-log(1-p))`, `1 - exp(-y)`,
   and `1 - (1 + R exp(x))⁻¹^2` bounds with zero floating-point arithmetic.
-/

namespace HaldaneD6Transport.MatrixCalculus

open scoped BigOperators Matrix
open Matrix Filter Topology PurityBootstrap.MatrixTools PurityBootstrap.LieTrotter

/-! ## Section 1: Ascending Eigenvalues & Weyl Eigenvalue Monotonicity -/

section Weyl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ascending eigenvalues `λ_0 ≤ λ_1 ≤ ... ≤ λ_{d-1}` of a real symmetric matrix `H`. -/
noncomputable def ascEigs {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    Fin (Fintype.card ι) → ℝ :=
  fun k => hH.eigenvalues₀ k.rev

/-- Orthonormal eigenbasis of `H` indexed in ascending eigenvalue order `0 ≤ ... ≤ d-1`. -/
noncomputable def ascBasis {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card ι)) ℝ (EuclideanSpace ℝ ι) :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace).reindex
    Fin.revPerm

lemma ascEigs_mono {H : Matrix ι ι ℝ} (hH : H.IsHermitian) : Monotone (ascEigs hH) := by
  intro i j hij
  exact hH.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

lemma mulVec_ascBasis {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (k : Fin (Fintype.card ι)) :
    H *ᵥ (ascBasis hH k).ofLp = (ascEigs hH k) • (ascBasis hH k).ofLp := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have h1 := hH.mulVec_eigenvectorBasis (e k.rev)
  have hb : (ascBasis hH k).ofLp = (hH.eigenvectorBasis (e k.rev)).ofLp := by
    simp [ascBasis, Matrix.IsHermitian.eigenvectorBasis, OrthonormalBasis.reindex_apply, e]
  have he : ascEigs hH k = hH.eigenvalues (e k.rev) := by
    simp [ascEigs, Matrix.IsHermitian.eigenvalues, e]
  rw [hb, he]
  exact h1

lemma sum_ascEigs_eq_sum_eigenvalues {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    ∑ k : Fin (Fintype.card ι), f (ascEigs hH k) = ∑ i : ι, f (hH.eigenvalues i) := by
  have h1 : ∑ k : Fin (Fintype.card ι), f (hH.eigenvalues₀ k.rev) =
      ∑ k : Fin (Fintype.card ι), f (hH.eigenvalues₀ k) :=
    Equiv.sum_comp Fin.revPerm (fun k => f (hH.eigenvalues₀ k))
  have h2 : ∑ i : ι, f (hH.eigenvalues i) =
      ∑ k : Fin (Fintype.card ι), f (hH.eigenvalues₀ k) :=
    Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm (fun k => f (hH.eigenvalues₀ k))
  exact h1.trans h2.symm

lemma matZ_eq_sum_ascEigs {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (b : ℝ) :
    matZ H hH b = ∑ k : Fin (Fintype.card ι), Real.exp (-b * ascEigs hH k) :=
  (sum_ascEigs_eq_sum_eigenvalues hH (fun x => Real.exp (-b * x))).symm

lemma ascBasis_quad_eq {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (u : EuclideanSpace ℝ ι) :
    dotProduct u.ofLp (H *ᵥ u.ofLp) =
      ∑ k : Fin (Fintype.card ι), ascEigs hH k * ((ascBasis hH).repr u k) ^ 2 := by
  let b := ascBasis hH
  have hu : u.ofLp = ∑ k : Fin (Fintype.card ι), (b.repr u k) • (b k).ofLp := by
    have h1 := congrArg WithLp.ofLp (b.sum_repr u)
    rw [WithLp.ofLp_sum] at h1
    simpa using h1.symm
  have hcoord : ∀ k, dotProduct u.ofLp (b k).ofLp = b.repr u k := fun k => by
    rw [OrthonormalBasis.repr_apply_apply]
    simp [EuclideanSpace.inner_eq_star_dotProduct]
  have hHu : H *ᵥ u.ofLp =
      ∑ k : Fin (Fintype.card ι), (ascEigs hH k * b.repr u k) • (b k).ofLp := by
    conv_lhs => rw [hu]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, mulVec_ascBasis hH k, smul_smul, mul_comm]
  rw [hHu, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dotProduct_smul, smul_eq_mul, hcoord k]
  ring

lemma ascBasis_norm_sq_eq {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (u : EuclideanSpace ℝ ι) :
    dotProduct u.ofLp u.ofLp = ∑ k : Fin (Fintype.card ι), ((ascBasis hH).repr u k) ^ 2 := by
  let b := ascBasis hH
  have hsq : ‖b.repr u‖ ^ 2 = ‖u‖ ^ 2 := by rw [b.repr.norm_map]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  have hL : ∑ k : Fin (Fintype.card ι), ‖(b.repr u) k‖ ^ 2 =
      ∑ k : Fin (Fintype.card ι), ((b.repr u) k) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
  have hR : ∑ i : ι, ‖u i‖ ^ 2 = dotProduct u.ofLp u.ofLp := by
    simp [dotProduct, Real.norm_eq_abs, sq]
  linarith

/-- **Weyl Eigenvalue Monotonicity** for real symmetric matrices:
if `v ⬝ᵥ A *ᵥ v ≤ v ⬝ᵥ B *ᵥ v` for all `v`, then `λ_k↑(A) ≤ λ_k↑(B)` for every rank `k`. -/
theorem weyl_ascEigs_le {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hle : ∀ v : ι → ℝ, dotProduct v (A *ᵥ v) ≤ dotProduct v (B *ᵥ v))
    (k : Fin (Fintype.card ι)) :
    ascEigs hA k ≤ ascEigs hB k := by
  by_contra hlt; push Not at hlt
  let d := Fintype.card ι
  let I_B : Type := {j : Fin d // j ≤ k}
  let I_A : Type := {j : Fin d // k ≤ j}
  let vB : I_B → EuclideanSpace ℝ ι := fun j => ascBasis hB j.1
  let vA : I_A → EuclideanSpace ℝ ι := fun j => ascBasis hA j.1
  have hliB : LinearIndependent ℝ vB :=
    (ascBasis hB).orthonormal.linearIndependent.comp (fun j : I_B => j.1) Subtype.val_injective
  have hliA : LinearIndependent ℝ vA :=
    (ascBasis hA).orthonormal.linearIndependent.comp (fun j : I_A => j.1) Subtype.val_injective
  let SB : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ (Set.range vB)
  let SA : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ (Set.range vA)
  have hdimB : Module.finrank ℝ SB = Fintype.card I_B := finrank_span_eq_card hliB
  have hdimA : Module.finrank ℝ SA = Fintype.card I_A := finrank_span_eq_card hliA
  have hcardB : Fintype.card I_B = k.val + 1 := by
    have hbij : Fintype.card I_B = (Finset.univ.filter (fun j : Fin d => j ≤ k)).card := by
      rw [Fintype.card_subtype]
    rw [hbij]
    have hset : Finset.univ.filter (fun j : Fin d => j ≤ k) = Finset.Iic k := by
      ext j; simp
    rw [hset, Fin.card_Iic]
  have hcardA : Fintype.card I_A = d - k.val := by
    have hbij : Fintype.card I_A = (Finset.univ.filter (fun j : Fin d => k ≤ j)).card := by
      rw [Fintype.card_subtype]
    rw [hbij]
    have hset : Finset.univ.filter (fun j : Fin d => k ≤ j) = Finset.Ici k := by
      ext j; simp
    rw [hset, Fin.card_Ici]
  have hnot_disj : ¬ Disjoint SB SA := by
    intro hdisj
    have hsum := Submodule.finrank_add_finrank_le_of_disjoint hdisj
    have hfull : Module.finrank ℝ (EuclideanSpace ℝ ι) = d := finrank_euclideanSpace
    rw [hdimB, hdimA, hcardB, hcardA, hfull] at hsum
    omega
  have hne_bot : SB ⊓ SA ≠ ⊥ := fun h => hnot_disj (disjoint_iff.mpr h)
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨u, hu_mem, hu_ne⟩
  have huB : u ∈ SB := hu_mem.1
  have huA : u ∈ SA := hu_mem.2
  have hu_pos : 0 < dotProduct u.ofLp u.ofLp := by
    have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    rw [EuclideanSpace.norm_sq_eq] at hnorm_pos
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hnorm_pos
  -- Coordinates of `u ∈ SB` vanish for `j > k`
  have hcoordB : ∀ j : Fin d, ¬ j ≤ k → (ascBasis hB).repr u j = 0 := by
    intro j hj
    rw [OrthonormalBasis.repr_apply_apply]
    have horth : ∀ x ∈ SB, @inner ℝ _ _ (ascBasis hB j) x = 0 := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        have hne : j ≠ i.1 := fun heq => hj (heq ▸ i.2)
        exact (ascBasis hB).orthonormal.2 hne
      · simp
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    exact horth u huB
  -- Coordinates of `u ∈ SA` vanish for `j < k`
  have hcoordA : ∀ j : Fin d, ¬ k ≤ j → (ascBasis hA).repr u j = 0 := by
    intro j hj
    rw [OrthonormalBasis.repr_apply_apply]
    have horth : ∀ x ∈ SA, @inner ℝ _ _ (ascBasis hA j) x = 0 := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        have hne : j ≠ i.1 := fun heq => hj (heq ▸ i.2)
        exact (ascBasis hA).orthonormal.2 hne
      · simp
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    exact horth u huA
  -- Upper Rayleigh bound from `u ∈ SB`
  have hBu_le : dotProduct u.ofLp (B *ᵥ u.ofLp) ≤ ascEigs hB k * dotProduct u.ofLp u.ofLp := by
    rw [ascBasis_quad_eq hB u, ascBasis_norm_sq_eq hB u, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hjk : j ≤ k
    · exact mul_le_mul_of_nonneg_right (ascEigs_mono hB hjk) (sq_nonneg _)
    · rw [hcoordB j hjk]; simp
  -- Lower Rayleigh bound from `u ∈ SA`
  have hAu_ge : ascEigs hA k * dotProduct u.ofLp u.ofLp ≤ dotProduct u.ofLp (A *ᵥ u.ofLp) := by
    rw [ascBasis_quad_eq hA u, ascBasis_norm_sq_eq hA u, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hkj : k ≤ j
    · exact mul_le_mul_of_nonneg_right (ascEigs_mono hA hkj) (sq_nonneg _)
    · rw [hcoordA j hkj]; simp
  have hAB := hle u.ofLp
  have hlt_mul : ascEigs hB k * dotProduct u.ofLp u.ofLp <
      ascEigs hA k * dotProduct u.ofLp u.ofLp := mul_lt_mul_of_pos_right hlt hu_pos
  linarith

/-- Adding a scalar multiple `c • 1` shifts every ascending eigenvalue by `c`. -/
lemma ascEigs_add_smul_one {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (c : ℝ)
    (hHc : (H + c • (1 : Matrix ι ι ℝ)).IsHermitian) (k : Fin (Fintype.card ι)) :
    ascEigs hHc k = ascEigs hH k + c := by
  have h1 : ascEigs hH k + c ≤ ascEigs hHc k := by
    -- Apply Weyl monotonicity between `H + c•1` and itself? Better: use `ascEigs` invariance via quadratic form!
    -- Actually prove `weyl_ascEigs_le` twice after proving `ascEigs_smul_add`?
    -- Directly: let `u` be in the shifted eigenspace or compare with shifted `H`:
    -- Even simpler: prove `H + c•1` has the exact same eigenvectors with eigenvalues `ascEigs hH j + c`!
    by_contra hlt; push Not at hlt
    let d := Fintype.card ι
    let I_B : Type := {j : Fin d // j ≤ k}
    let I_A : Type := {j : Fin d // k ≤ j}
    let vB : I_B → EuclideanSpace ℝ ι := fun j => ascBasis hHc j.1
    let vA : I_A → EuclideanSpace ℝ ι := fun j => ascBasis hH j.1
    have hliB : LinearIndependent ℝ vB :=
      (ascBasis hHc).orthonormal.linearIndependent.comp (fun j : I_B => j.1) Subtype.val_injective
    have hliA : LinearIndependent ℝ vA :=
      (ascBasis hH).orthonormal.linearIndependent.comp (fun j : I_A => j.1) Subtype.val_injective
    let SB := Submodule.span ℝ (Set.range vB)
    let SA := Submodule.span ℝ (Set.range vA)
    have hcardB : Fintype.card I_B = k.val + 1 := by
      rw [Fintype.card_subtype]
      have hset : Finset.univ.filter (fun j : Fin d => j ≤ k) = Finset.Iic k := by ext j; simp
      rw [hset, Fin.card_Iic]
    have hcardA : Fintype.card I_A = d - k.val := by
      rw [Fintype.card_subtype]
      have hset : Finset.univ.filter (fun j : Fin d => k ≤ j) = Finset.Ici k := by ext j; simp
      rw [hset, Fin.card_Ici]
    have hne_bot : SB ⊓ SA ≠ ⊥ := by
      intro hbot
      have hsum := Submodule.finrank_add_finrank_le_of_disjoint (disjoint_iff.mpr hbot)
      rw [finrank_span_eq_card hliB, finrank_span_eq_card hliA, hcardB, hcardA,
        finrank_euclideanSpace] at hsum
      omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨u, hu_mem, hu_ne⟩
    have hu_pos : 0 < dotProduct u.ofLp u.ofLp := by
      have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
      rw [EuclideanSpace.norm_sq_eq] at hnorm_pos
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hnorm_pos
    have hcoordB : ∀ j : Fin d, ¬ j ≤ k → (ascBasis hHc).repr u j = 0 := fun j hj => by
      rw [OrthonormalBasis.repr_apply_apply]
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
        (fun a x _ hx => by rw [inner_smul_right, hx, mul_zero]) hu_mem.1
      rintro _ ⟨i, rfl⟩
      exact (ascBasis hHc).orthonormal.2 (fun heq => hj (heq ▸ i.2))
    have hcoordA : ∀ j : Fin d, ¬ k ≤ j → (ascBasis hH).repr u j = 0 := fun j hj => by
      rw [OrthonormalBasis.repr_apply_apply]
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
        (fun a x _ hx => by rw [inner_smul_right, hx, mul_zero]) hu_mem.2
      rintro _ ⟨i, rfl⟩
      exact (ascBasis hH).orthonormal.2 (fun heq => hj (heq ▸ i.2))
    have hBu : dotProduct u.ofLp ((H + c • 1) *ᵥ u.ofLp) ≤ ascEigs hHc k * dotProduct u.ofLp u.ofLp := by
      rw [ascBasis_quad_eq hHc u, ascBasis_norm_sq_eq hHc u, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hjk : j ≤ k
      · exact mul_le_mul_of_nonneg_right (ascEigs_mono hHc hjk) (sq_nonneg _)
      · rw [hcoordB j hjk]; simp
    have hAu : ascEigs hH k * dotProduct u.ofLp u.ofLp ≤ dotProduct u.ofLp (H *ᵥ u.ofLp) := by
      rw [ascBasis_quad_eq hH u, ascBasis_norm_sq_eq hH u, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hkj : k ≤ j
      · exact mul_le_mul_of_nonneg_right (ascEigs_mono hH hkj) (sq_nonneg _)
      · rw [hcoordA j hkj]; simp
    have hshift : dotProduct u.ofLp ((H + c • 1) *ᵥ u.ofLp) =
        dotProduct u.ofLp (H *ᵥ u.ofLp) + c * dotProduct u.ofLp u.ofLp := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    have hlt_mul : ascEigs hHc k * dotProduct u.ofLp u.ofLp <
        (ascEigs hH k + c) * dotProduct u.ofLp u.ofLp := mul_lt_mul_of_pos_right hlt hu_pos
    linarith
  have h2 : ascEigs hHc k ≤ ascEigs hH k + c := by
    by_contra hlt; push Not at hlt
    let d := Fintype.card ι
    let I_B : Type := {j : Fin d // j ≤ k}
    let I_A : Type := {j : Fin d // k ≤ j}
    let vB : I_B → EuclideanSpace ℝ ι := fun j => ascBasis hH j.1
    let vA : I_A → EuclideanSpace ℝ ι := fun j => ascBasis hHc j.1
    have hliB : LinearIndependent ℝ vB :=
      (ascBasis hH).orthonormal.linearIndependent.comp (fun j : I_B => j.1) Subtype.val_injective
    have hliA : LinearIndependent ℝ vA :=
      (ascBasis hHc).orthonormal.linearIndependent.comp (fun j : I_A => j.1) Subtype.val_injective
    let SB := Submodule.span ℝ (Set.range vB)
    let SA := Submodule.span ℝ (Set.range vA)
    have hcardB : Fintype.card I_B = k.val + 1 := by
      rw [Fintype.card_subtype]
      have hset : Finset.univ.filter (fun j : Fin d => j ≤ k) = Finset.Iic k := by ext j; simp
      rw [hset, Fin.card_Iic]
    have hcardA : Fintype.card I_A = d - k.val := by
      rw [Fintype.card_subtype]
      have hset : Finset.univ.filter (fun j : Fin d => k ≤ j) = Finset.Ici k := by ext j; simp
      rw [hset, Fin.card_Ici]
    have hne_bot : SB ⊓ SA ≠ ⊥ := by
      intro hbot
      have hsum := Submodule.finrank_add_finrank_le_of_disjoint (disjoint_iff.mpr hbot)
      rw [finrank_span_eq_card hliB, finrank_span_eq_card hliA, hcardB, hcardA,
        finrank_euclideanSpace] at hsum
      omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨u, hu_mem, hu_ne⟩
    have hu_pos : 0 < dotProduct u.ofLp u.ofLp := by
      have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
      rw [EuclideanSpace.norm_sq_eq] at hnorm_pos
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hnorm_pos
    have hcoordB : ∀ j : Fin d, ¬ j ≤ k → (ascBasis hH).repr u j = 0 := fun j hj => by
      rw [OrthonormalBasis.repr_apply_apply]
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
        (fun a x _ hx => by rw [inner_smul_right, hx, mul_zero]) hu_mem.1
      rintro _ ⟨i, rfl⟩
      exact (ascBasis hH).orthonormal.2 (fun heq => hj (heq ▸ i.2))
    have hcoordA : ∀ j : Fin d, ¬ k ≤ j → (ascBasis hHc).repr u j = 0 := fun j hj => by
      rw [OrthonormalBasis.repr_apply_apply]
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
        (fun a x _ hx => by rw [inner_smul_right, hx, mul_zero]) hu_mem.2
      rintro _ ⟨i, rfl⟩
      exact (ascBasis hHc).orthonormal.2 (fun heq => hj (heq ▸ i.2))
    have hBu : dotProduct u.ofLp (H *ᵥ u.ofLp) ≤ ascEigs hH k * dotProduct u.ofLp u.ofLp := by
      rw [ascBasis_quad_eq hH u, ascBasis_norm_sq_eq hH u, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hjk : j ≤ k
      · exact mul_le_mul_of_nonneg_right (ascEigs_mono hH hjk) (sq_nonneg _)
      · rw [hcoordB j hjk]; simp
    have hAu : ascEigs hHc k * dotProduct u.ofLp u.ofLp ≤ dotProduct u.ofLp ((H + c • 1) *ᵥ u.ofLp) := by
      rw [ascBasis_quad_eq hHc u, ascBasis_norm_sq_eq hHc u, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hkj : k ≤ j
      · exact mul_le_mul_of_nonneg_right (ascEigs_mono hHc hkj) (sq_nonneg _)
      · rw [hcoordA j hkj]; simp
    have hshift : dotProduct u.ofLp ((H + c • 1) *ᵥ u.ofLp) =
        dotProduct u.ofLp (H *ᵥ u.ofLp) + c * dotProduct u.ofLp u.ofLp := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    have hlt_mul : (ascEigs hH k + c) * dotProduct u.ofLp u.ofLp <
        ascEigs hHc k * dotProduct u.ofLp u.ofLp := mul_lt_mul_of_pos_right hlt hu_pos
    linarith
  linarith

/-- **One-Sided Weyl Gap Loss**: if `c_lo • I ⪯ B - A ⪯ c_hi • I` in quadratic-form sense,
then for every rank `k` and ground slot `k₀` (in fact every pair `k, k₀`),
`(λ_k↑(A) - λ_{k₀}↑(A)) - (c_hi - c_lo) ≤ λ_k↑(B) - λ_{k₀}↑(B)`. -/
theorem weyl_gap_loss {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {c_lo c_hi : ℝ}
    (hlo : ∀ v : ι → ℝ, dotProduct v (A *ᵥ v) + c_lo * dotProduct v v ≤ dotProduct v (B *ᵥ v))
    (hhi : ∀ v : ι → ℝ, dotProduct v (B *ᵥ v) ≤ dotProduct v (A *ᵥ v) + c_hi * dotProduct v v)
    (k k₀ : Fin (Fintype.card ι)) :
    (ascEigs hA k - ascEigs hA k₀) - (c_hi - c_lo) ≤ ascEigs hB k - ascEigs hB k₀ := by
  have hAlo : (A + c_lo • (1 : Matrix ι ι ℝ)).IsHermitian := by
    refine hA.add ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; simp
  have hAhi : (A + c_hi • (1 : Matrix ι ι ℝ)).IsHermitian := by
    refine hA.add ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; simp
  have h1 : ascEigs hAlo k ≤ ascEigs hB k := weyl_ascEigs_le hAlo hB (fun v => by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    exact hlo v) k
  have h2 : ascEigs hB k₀ ≤ ascEigs hAhi k₀ := weyl_ascEigs_le hB hAhi (fun v => by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    exact hhi v) k₀
  rw [ascEigs_add_smul_one hA c_lo hAlo k] at h1
  rw [ascEigs_add_smul_one hA c_hi hAhi k₀] at h2
  linarith

end Weyl

/-! ## Section 2: Matrix Exponential Derivative & Log-Partition Curvature Bounds -/

section LogPartitionCalculus

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Operator

private lemma opNorm_one_le : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
  by_cases hne : Nonempty n
  · rw [Matrix.linfty_opNorm_def]
    have hsup : Finset.univ.sup (fun i : n => ∑ j : n, ‖(1 : Matrix n n ℝ) i j‖₊) ≤ (1 : NNReal) := by
      refine Finset.sup_le fun i _ => ?_
      have h1 : ∑ j : n, ‖(1 : Matrix n n ℝ) i j‖₊ = (1 : NNReal) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Matrix.one_apply, Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      exact h1.le
    exact_mod_cast hsup
  · haveI : IsEmpty n := not_nonempty_iff.mp hne
    rw [Matrix.linfty_opNorm_def]; simp

private lemma opNorm_pow_le (x : Matrix n n ℝ) : ∀ k : ℕ, ‖x ^ k‖ ≤ ‖x‖ ^ k
  | 0 => by simpa using (opNorm_one_le (n := n))
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (opNorm_pow_le x k) (norm_nonneg x))

/-- Exact divided-difference exponential kernel `φ(x, y) = ∑_{m=0}^∞ ((m+1)!)⁻¹ ∑_{p=0}^m x^{m-p} y^p`. -/
noncomputable def expDivDiff (x y : ℝ) : ℝ :=
  ∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ * ∑ p ∈ Finset.range (m + 1), x ^ (m - p) * y ^ p

private lemma summable_expDivDiff (x y : ℝ) :
    Summable (fun m : ℕ => ((m + 1).factorial : ℝ)⁻¹ * ∑ p ∈ Finset.range (m + 1), x ^ (m - p) * y ^ p) := by
  set M := max |x| |y| + 1
  have hM : 0 ≤ M := by positivity
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial M) fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m + 1).factorial : ℝ)⁻¹)]
  have hsum : |∑ p ∈ Finset.range (m + 1), x ^ (m - p) * y ^ p| ≤ (m + 1 : ℝ) * M ^ m := by
    calc |∑ p ∈ Finset.range (m + 1), x ^ (m - p) * y ^ p|
        ≤ ∑ p ∈ Finset.range (m + 1), |x ^ (m - p) * y ^ p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ Finset.range (m + 1), M ^ m := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_le : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          rw [abs_mul, abs_pow, abs_pow]
          have hx : |x| ≤ M := by dsimp [M]; linarith [le_max_left |x| |y|]
          have hy : |y| ≤ M := by dsimp [M]; linarith [le_max_right |x| |y|]
          calc |x| ^ (m - p) * |y| ^ p
              ≤ M ^ (m - p) * M ^ p := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _)
                  (pow_le_pow_left₀ (abs_nonneg _) hy _) (pow_nonneg (abs_nonneg _) _) (pow_nonneg hM _)
            _ = M ^ (m - p + p) := (pow_add M _ _).symm
            _ = M ^ m := by rw [Nat.sub_add_cancel hp_le]
      _ = (m + 1 : ℝ) * M ^ m := by simp
  calc ((m + 1).factorial : ℝ)⁻¹ * |∑ p ∈ Finset.range (m + 1), x ^ (m - p) * y ^ p|
      ≤ ((m + 1).factorial : ℝ)⁻¹ * ((m + 1 : ℝ) * M ^ m) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = M ^ m / (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        push_cast
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [hm1, hmf]

lemma expDivDiff_self (x : ℝ) : expDivDiff x x = Real.exp x := by
  unfold expDivDiff
  have hterm : ∀ m : ℕ,
      ((m + 1).factorial : ℝ)⁻¹ * ∑ p ∈ Finset.range (m + 1), x ^ (m - p) * x ^ p =
      x ^ m / (m.factorial : ℝ) := fun m => by
    have hsum : ∑ p ∈ Finset.range (m + 1), x ^ (m - p) * x ^ p = (m + 1 : ℝ) * x ^ m := by
      have hconst : ∀ p ∈ Finset.range (m + 1), x ^ (m - p) * x ^ p = x ^ m := fun p hp => by
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    rw [hsum, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1, hmf]
  simp_rw [hterm]
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x).tsum_eq

lemma expDivDiff_mul_sub (x y : ℝ) : expDivDiff x y * (x - y) = Real.exp x - Real.exp y := by
  unfold expDivDiff
  rw [← tsum_mul_right]
  have htel : ∀ m : ℕ,
      ((m + 1).factorial : ℝ)⁻¹ * (∑ p ∈ Finset.range (m + 1), x ^ (m - p) * y ^ p) * (x - y) =
      x ^ (m + 1) / ((m + 1).factorial : ℝ) - y ^ (m + 1) / ((m + 1).factorial : ℝ) := fun m => by
    have hgeom : (∑ p ∈ Finset.range (m + 1), x ^ (m - p) * y ^ p) * (x - y) = x ^ (m + 1) - y ^ (m + 1) := by
      have h := geom_sum₂_mul x y (m + 1)
      have hrev : ∑ p ∈ Finset.range (m + 1), x ^ (m - p) * y ^ p =
          ∑ p ∈ Finset.range (m + 1), x ^ p * y ^ (m - p) := by
        rw [← Finset.sum_range_reflect (fun p => x ^ p * y ^ (m - p)) (m + 1)]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have h1 : m + 1 - 1 - p = m - p := by omega
        have h2 : m - (m - p) = p := by omega
        rw [h1, h2]
      rw [hrev]
      simpa [Nat.succ_sub_one] using h
    rw [mul_assoc, hgeom, inv_mul_eq_div, sub_div]
  simp_rw [htel]
  have hsx : Summable (fun m : ℕ => x ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial x).comp_injective Nat.succ_injective
  have hsy : Summable (fun m : ℕ => y ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial y).comp_injective Nat.succ_injective
  rw [hsx.tsum_sub hsy]
  have hshift : ∀ z : ℝ, ∑' m : ℕ, z ^ (m + 1) / ((m + 1).factorial : ℝ) = Real.exp z - 1 := fun z => by
    have hfull : ∑' m : ℕ, z ^ m / (m.factorial : ℝ) = Real.exp z := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) z).tsum_eq
    have h0 := (Real.summable_pow_div_factorial z).tsum_eq_zero_add
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h0
    linarith
  rw [hshift x, hshift y]
  ring

lemma expDivDiff_pos (x y : ℝ) : 0 < expDivDiff x y := by
  by_cases hxy : x = y
  · subst hxy; rw [expDivDiff_self]; exact Real.exp_pos _
  · have hmul := expDivDiff_mul_sub x y
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hnum : Real.exp x - Real.exp y < 0 := sub_neg.mpr (Real.exp_strictMono hlt)
      have hden : x - y < 0 := sub_neg.mpr hlt
      have heq : expDivDiff x y = (Real.exp x - Real.exp y) / (x - y) :=
        eq_div_of_mul_eq (sub_ne_zero.mpr hxy) hmul
      rw [heq]; exact div_pos_of_neg_of_neg hnum hden
    · have hnum : 0 < Real.exp x - Real.exp y := sub_pos.mpr (Real.exp_strictMono hgt)
      have hden : 0 < x - y := sub_pos.mpr hgt
      have heq : expDivDiff x y = (Real.exp x - Real.exp y) / (x - y) :=
        eq_div_of_mul_eq (sub_ne_zero.mpr hxy) hmul
      rw [heq]; exact div_pos hnum hden

private lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u - Real.exp (-u) ≤ u * (Real.exp u + Real.exp (-u)) := by
  let g : ℝ → ℝ := fun t => t * (Real.exp t + Real.exp (-t)) - (Real.exp t - Real.exp (-t))
  have hderiv : ∀ t : ℝ, HasDerivAt g (t * (Real.exp t - Real.exp (-t))) t := fun t => by
    have h1 : HasDerivAt (fun s => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h3 : HasDerivAt (fun s => Real.exp s + Real.exp (-s)) (Real.exp t + Real.exp (-t) * (-1)) t :=
      h1.fun_add h2
    have h4 : HasDerivAt (fun s => s * (Real.exp s + Real.exp (-s)))
        (1 * (Real.exp t + Real.exp (-t)) + t * (Real.exp t + Real.exp (-t) * (-1))) t :=
      (hasDerivAt_id t).fun_mul h3
    have h5 : HasDerivAt (fun s => Real.exp s - Real.exp (-s)) (Real.exp t - Real.exp (-t) * (-1)) t :=
      h1.fun_sub h2
    exact (h4.fun_sub h5).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    have hexp : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp ht])
    exact mul_nonneg (le_of_lt (Set.mem_Ioi.mp ht)) (sub_nonneg.mpr hexp)
  have hge := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hu hu
  dsimp [g] at hge
  simp only [zero_mul, neg_zero, sub_self] at hge
  linarith

lemma expDivDiff_le_avg (x y : ℝ) : expDivDiff x y ≤ (Real.exp x + Real.exp y) / 2 := by
  have hsym : ∀ a b : ℝ, b < a → expDivDiff a b ≤ (Real.exp a + Real.exp b) / 2 := fun a b hba => by
    set u : ℝ := (a - b) / 2
    set m : ℝ := (a + b) / 2
    have hu : 0 < u := by dsimp [u]; linarith
    have ha : a = m + u := by dsimp [m, u]; ring
    have hb : b = m + (-u) := by dsimp [m, u]; ring
    have hmul := expDivDiff_mul_sub a b
    have heq : expDivDiff a b = (Real.exp a - Real.exp b) / (a - b) :=
      eq_div_of_mul_eq (by linarith) hmul
    rw [heq, div_le_iff₀ (by linarith : 0 < a - b)]
    have h1 := sinh_le_mul_cosh hu.le
    have h2 : Real.exp m * (Real.exp u - Real.exp (-u)) ≤
        Real.exp m * (u * (Real.exp u + Real.exp (-u))) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos m).le
    have hL : Real.exp a - Real.exp b = Real.exp m * (Real.exp u - Real.exp (-u)) := by
      rw [ha, hb, Real.exp_add, Real.exp_add]; ring
    have hR : (Real.exp a + Real.exp b) / 2 * (a - b) =
        Real.exp m * (u * (Real.exp u + Real.exp (-u))) := by
      have hab : a - b = 2 * u := by dsimp [u]; ring
      rw [hab, ha, hb, Real.exp_add, Real.exp_add]; ring
    linarith
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hcomm : expDivDiff x y = expDivDiff y x := by
      have h1 := expDivDiff_mul_sub x y
      have h2 := expDivDiff_mul_sub y x
      have hne : x - y ≠ 0 := by linarith
      apply mul_right_cancel₀ hne
      linarith
    rw [hcomm, add_comm]
    exact hsym y x hlt
  · rw [expDivDiff_self]; ring_nf; exact le_rfl
  · exact hsym x y hgt

set_option backward.isDefEq.respectTransparency false in
/-- Directional derivative of the finite-dimensional matrix exponential `s ↦ exp(A + s • B)`. -/
theorem hasDerivAt_exp_add_smul (A B : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (A + s • B))
      (∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ •
        ∑ p ∈ Finset.range (m + 1), (A + t • B) ^ (m - p) * B * (A + t • B) ^ p) t := by
  let g : ℕ → ℝ → Matrix n n ℝ := fun k s => ((k.factorial : ℝ)⁻¹) • (A + s • B) ^ k
  let g' : ℕ → ℝ → Matrix n n ℝ := fun k s =>
    match k with
    | 0 => 0
    | m + 1 => ((m + 1).factorial : ℝ)⁻¹ •
        ∑ p ∈ Finset.range (m + 1), (A + s • B) ^ (m - p) * B * (A + s • B) ^ p
  have hexp_eq : ∀ s : ℝ, NormedSpace.exp (A + s • B) = ∑' k : ℕ, g k s := fun s => by
    have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (A + s • B)
    have h' : HasSum (fun k => g k s) (NormedSpace.exp (A + s • B)) := by
      simpa [g, NormedSpace.expSeries_apply_eq] using h
    exact h'.tsum_eq.symm
  have hlin : ∀ s : ℝ, HasDerivAt (fun y : ℝ => A + y • B) B s := fun s => by
    have h1 := (hasDerivAt_id s).smul_const B
    simpa using (hasDerivAt_const s A).fun_add h1
  have hpow_deriv : ∀ (k : ℕ) (s : ℝ), HasDerivAt (fun y => (A + y • B) ^ k)
      (match k with
       | 0 => 0
       | m + 1 => ∑ p ∈ Finset.range (m + 1), (A + s • B) ^ (m - p) * B * (A + s • B) ^ p) s := by
    intro k s
    induction k with
    | zero => simpa using hasDerivAt_const s (1 : Matrix n n ℝ)
    | succ m ih =>
      have hmul := ih.fun_mul (hlin s)
      have hfun : (fun y : ℝ => (A + y • B) ^ (m + 1)) = (fun y => (A + y • B) ^ m * (A + y • B)) :=
        funext fun y => pow_succ _ m
      rw [hfun]
      refine hmul.congr_deriv ?_
      cases m with
      | zero => simp
      | succ m' =>
        dsimp only
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, pow_zero, Matrix.mul_one, Matrix.sum_mul]
        refine congrArg (· + (A + s • B) ^ (m' + 1) * B) ?_
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_le : p ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have hsub : m' + 1 - (p + 1) = m' - p := by omega
        rw [hsub, pow_succ, Matrix.mul_assoc, Matrix.mul_assoc]
  have hg_deriv : ∀ (k : ℕ) (s : ℝ), HasDerivAt (g k) (g' k s) s := fun k s => by
    dsimp [g, g']
    cases k with
    | zero => simpa using (hpow_deriv 0 s).const_smul ((Nat.factorial 0 : ℝ)⁻¹)
    | succ m => exact (hpow_deriv (m + 1) s).const_smul (((m + 1).factorial : ℝ)⁻¹)
  set M : ℝ := ‖A‖ + (|t| + 1) * ‖B‖ + 1
  have hM_nn : 0 ≤ M := by positivity
  let u : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | m + 1 => ‖B‖ * (M ^ m / (m.factorial : ℝ))
  have hu_summ : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial M).mul_left ‖B‖
  have hbound : ∀ (k : ℕ) (s : ℝ), s ∈ Set.Ioo (t - 1) (t + 1) → ‖g' k s‖ ≤ u k := by
    intro k s hs
    cases k with
    | zero => simp [g', u]
    | succ m =>
      dsimp [g', u]
      have hs_abs : |s| ≤ |t| + 1 := by
        rw [abs_le]
        have h1 := le_abs_self t
        have h2 := neg_le_abs t
        constructor <;> linarith [hs.1, hs.2]
      have hAs_le : ‖A + s • B‖ ≤ M := by
        calc ‖A + s • B‖ ≤ ‖A‖ + ‖s • B‖ := norm_add_le _ _
          _ = ‖A‖ + |s| * ‖B‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖A‖ + (|t| + 1) * ‖B‖ := by gcongr
          _ ≤ M := by dsimp [M]; linarith
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsum_le : ‖∑ p ∈ Finset.range (m + 1), (A + s • B) ^ (m - p) * B * (A + s • B) ^ p‖ ≤
          (m + 1 : ℝ) * (‖B‖ * M ^ m) := by
        calc ‖∑ p ∈ Finset.range (m + 1), (A + s • B) ^ (m - p) * B * (A + s • B) ^ p‖
            ≤ ∑ p ∈ Finset.range (m + 1), ‖(A + s • B) ^ (m - p) * B * (A + s • B) ^ p‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _p ∈ Finset.range (m + 1), ‖B‖ * M ^ m := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp_le : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
              calc ‖(A + s • B) ^ (m - p) * B * (A + s • B) ^ p‖
                  ≤ ‖(A + s • B) ^ (m - p)‖ * ‖B‖ * ‖(A + s • B) ^ p‖ :=
                    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
                _ ≤ M ^ (m - p) * ‖B‖ * M ^ p := by
                    have h1 : ‖(A + s • B) ^ (m - p)‖ ≤ M ^ (m - p) :=
                      (opNorm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hAs_le _)
                    have h2 : ‖(A + s • B) ^ p‖ ≤ M ^ p :=
                      (opNorm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hAs_le _)
                    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg B)) h2
                      (norm_nonneg _) (mul_nonneg (pow_nonneg hM_nn _) (norm_nonneg B))
                _ = ‖B‖ * (M ^ (m - p) * M ^ p) := by ring
                _ = ‖B‖ * M ^ m := by rw [← pow_add, Nat.sub_add_cancel hp_le]
          _ = (m + 1 : ℝ) * (‖B‖ * M ^ m) := by simp
      calc ((m + 1).factorial : ℝ)⁻¹ * ‖∑ p ∈ Finset.range (m + 1), (A + s • B) ^ (m - p) * B * (A + s • B) ^ p‖
          ≤ ((m + 1).factorial : ℝ)⁻¹ * ((m + 1 : ℝ) * (‖B‖ * M ^ m)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ‖B‖ * (M ^ m / (m.factorial : ℝ)) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
            push_cast
            have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
            have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
            field_simp [hm1, hmf]
  have ht_mem : t ∈ Set.Ioo (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hg0 : Summable (fun k => g k t) := by
    have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (A + t • B)
    simpa [g, NormedSpace.expSeries_apply_eq] using h.summable
  have hmain := hasDerivAt_tsum_of_isPreconnected hu_summ isOpen_Ioo isPreconnected_Ioo
    (fun k s _ => hg_deriv k s) hbound ht_mem hg0 ht_mem
  have hfun_eq : (fun s : ℝ => NormedSpace.exp (A + s • B)) = (fun s : ℝ => ∑' k : ℕ, g k s) :=
    funext hexp_eq
  rw [hfun_eq]
  have hsumm_g' : Summable (fun k => g' k t) :=
    Summable.of_norm_bounded hu_summ (fun k => hbound k t ht_mem)
  have hshift : ∑' k : ℕ, g' k t = ∑' m : ℕ, g' (m + 1) t := by
    rw [hsumm_g'.tsum_eq_zero_add]
    simp [g']
  rw [hshift] at hmain
  exact hmain

/-- Continuous linear map `X ↦ Tr(X * C)` on `Matrix n n ℝ`. -/
private noncomputable def traceMulCLM (C : Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => Matrix.trace (X * C)
      map_add' := fun X Y => by rw [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c X => by rw [Matrix.smul_mul, Matrix.trace_smul]; rfl }

set_option backward.isDefEq.respectTransparency false in
/-- First derivative of `s ↦ Tr(exp(A + s • B))` is `Tr(exp(A + t • B) * B)`. -/
theorem hasDerivAt_trace_exp_add_smul (A B : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Matrix.trace (NormedSpace.exp (A + s • B)))
      (Matrix.trace (NormedSpace.exp (A + t • B) * B)) t := by
  have h1 := (traceMulCLM (1 : Matrix n n ℝ)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_add_smul A B t)
  have hfun : (⇑(traceMulCLM (1 : Matrix n n ℝ)) ∘ fun s : ℝ => NormedSpace.exp (A + s • B)) =
      (fun s : ℝ => Matrix.trace (NormedSpace.exp (A + s • B))) := by
    funext s; simp [Function.comp_def, traceMulCLM]
  rw [hfun] at h1
  refine h1.congr_deriv ?_
  set At := A + t • B
  -- Pull `traceMulCLM 1` inside the `tsum`
  have hsumm_mat : Summable (fun m : ℕ => ((m + 1).factorial : ℝ)⁻¹ •
      ∑ p ∈ Finset.range (m + 1), At ^ (m - p) * B * At ^ p) := by
    set M := ‖At‖ + 1
    have hM : 0 ≤ M := by positivity
    refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial M).mul_left ‖B‖) fun m => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsum : ‖∑ p ∈ Finset.range (m + 1), At ^ (m - p) * B * At ^ p‖ ≤ (m + 1 : ℝ) * (‖B‖ * M ^ m) := by
      calc _ ≤ ∑ p ∈ Finset.range (m + 1), ‖At ^ (m - p) * B * At ^ p‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ Finset.range (m + 1), ‖B‖ * M ^ m := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_le : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
            have hAt : ‖At‖ ≤ M := by dsimp [M]; linarith
            calc ‖At ^ (m - p) * B * At ^ p‖
                ≤ ‖At ^ (m - p)‖ * ‖B‖ * ‖At ^ p‖ :=
                  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
              _ ≤ M ^ (m - p) * ‖B‖ * M ^ p := by
                  have ha : ‖At ^ (m - p)‖ ≤ M ^ (m - p) :=
                    (opNorm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hAt _)
                  have hb : ‖At ^ p‖ ≤ M ^ p :=
                    (opNorm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hAt _)
                  exact mul_le_mul (mul_le_mul_of_nonneg_right ha (norm_nonneg B)) hb
                    (norm_nonneg _) (mul_nonneg (pow_nonneg hM _) (norm_nonneg B))
              _ = ‖B‖ * (M ^ (m - p) * M ^ p) := by ring
              _ = ‖B‖ * M ^ m := by rw [← pow_add, Nat.sub_add_cancel hp_le]
        _ = (m + 1 : ℝ) * (‖B‖ * M ^ m) := by simp
    calc ((m + 1).factorial : ℝ)⁻¹ * ‖∑ p ∈ Finset.range (m + 1), At ^ (m - p) * B * At ^ p‖
        ≤ ((m + 1).factorial : ℝ)⁻¹ * ((m + 1 : ℝ) * (‖B‖ * M ^ m)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ‖B‖ * (M ^ m / (m.factorial : ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          push_cast
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          field_simp [hm1, hmf]
  rw [(traceMulCLM (1 : Matrix n n ℝ)).map_tsum hsumm_mat]
  have hterm : ∀ m : ℕ,
      traceMulCLM (1 : Matrix n n ℝ) (((m + 1).factorial : ℝ)⁻¹ •
        ∑ p ∈ Finset.range (m + 1), At ^ (m - p) * B * At ^ p) =
      traceMulCLM B (((m.factorial : ℝ)⁻¹) • At ^ m) := fun m => by
    simp only [traceMulCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have hcyc : ∀ p ∈ Finset.range (m + 1),
        Matrix.trace (At ^ (m - p) * B * At ^ p) = Matrix.trace (At ^ m * B) := fun p hp => by
      have hp_le : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      calc Matrix.trace (At ^ (m - p) * B * At ^ p)
          = Matrix.trace (At ^ p * (At ^ (m - p) * B)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((At ^ p * At ^ (m - p)) * B) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (At ^ (p + (m - p)) * B) := by rw [← pow_add]
        _ = Matrix.trace (At ^ m * B) := by rw [Nat.add_sub_of_le hp_le]
    rw [Finset.sum_congr rfl hcyc, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.factorial_succ, Nat.cast_mul]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1, hmf]
  simp_rw [hterm]
  have hexp_has : HasSum (fun m : ℕ => ((m.factorial : ℝ)⁻¹) • At ^ m) (NormedSpace.exp At) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) At
  rw [← (traceMulCLM B).map_tsum hexp_has.summable, hexp_has.tsum_eq]
  rfl

/-- Spectral divided-difference Hessian scalar value for real symmetric `At` and `B`. -/
private noncomputable def hessianVal {At : Matrix n n ℝ} (hAt : At.IsHermitian) (B : Matrix n n ℝ) : ℝ :=
  let U : Matrix n n ℝ := hAt.eigenvectorUnitary
  let C : Matrix n n ℝ := Uᵀ * B * U
  ∑ i : n, ∑ j : n, (C i j) ^ 2 * expDivDiff (hAt.eigenvalues i) (hAt.eigenvalues j)

set_option backward.isDefEq.respectTransparency false in
/-- Exact spectral divided-difference Hessian of `s ↦ Tr(exp(A + s • B))` for real symmetric `A, B`. -/
theorem hasDerivAt_trace_exp_mul_symm {A B : Matrix n n ℝ}
    (hB : B.IsHermitian) (t : ℝ) (hAt : (A + t • B).IsHermitian) :
    HasDerivAt (fun s : ℝ => Matrix.trace (NormedSpace.exp (A + s • B) * B))
      (hessianVal hAt B) t := by
  let At : Matrix n n ℝ := A + t • B
  let U : Matrix n n ℝ := hAt.eigenvectorUnitary
  let C : Matrix n n ℝ := Uᵀ * B * U
  have h1 := (traceMulCLM B).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_add_smul A B t)
  have hfun : (⇑(traceMulCLM B) ∘ fun s : ℝ => NormedSpace.exp (A + s • B)) =
      (fun s : ℝ => Matrix.trace (NormedSpace.exp (A + s • B) * B)) := rfl
  rw [hfun] at h1
  refine h1.congr_deriv ?_
  change traceMulCLM B (∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ •
    ∑ p ∈ Finset.range (m + 1), At ^ (m - p) * B * At ^ p) =
    ∑ i : n, ∑ j : n, (C i j) ^ 2 * expDivDiff (hAt.eigenvalues i) (hAt.eigenvalues j)
  -- Pull `traceMulCLM B` inside the `tsum` and conjugate by the orthogonal eigenbasis `U`
  have hsumm_mat : Summable (fun m : ℕ => ((m + 1).factorial : ℝ)⁻¹ •
      ∑ p ∈ Finset.range (m + 1), At ^ (m - p) * B * At ^ p) := by
    set M := ‖At‖ + 1
    have hM : 0 ≤ M := by positivity
    refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial M).mul_left ‖B‖) fun m => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsum : ‖∑ p ∈ Finset.range (m + 1), At ^ (m - p) * B * At ^ p‖ ≤ (m + 1 : ℝ) * (‖B‖ * M ^ m) := by
      calc _ ≤ ∑ p ∈ Finset.range (m + 1), ‖At ^ (m - p) * B * At ^ p‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ Finset.range (m + 1), ‖B‖ * M ^ m := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_le : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
            have hAt_le : ‖At‖ ≤ M := by dsimp [M]; linarith
            calc ‖At ^ (m - p) * B * At ^ p‖
                ≤ ‖At ^ (m - p)‖ * ‖B‖ * ‖At ^ p‖ :=
                  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
              _ ≤ M ^ (m - p) * ‖B‖ * M ^ p := by
                  have ha : ‖At ^ (m - p)‖ ≤ M ^ (m - p) :=
                    (opNorm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hAt_le _)
                  have hb : ‖At ^ p‖ ≤ M ^ p :=
                    (opNorm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hAt_le _)
                  exact mul_le_mul (mul_le_mul_of_nonneg_right ha (norm_nonneg B)) hb
                    (norm_nonneg _) (mul_nonneg (pow_nonneg hM _) (norm_nonneg B))
              _ = ‖B‖ * (M ^ (m - p) * M ^ p) := by ring
              _ = ‖B‖ * M ^ m := by rw [← pow_add, Nat.sub_add_cancel hp_le]
        _ = (m + 1 : ℝ) * (‖B‖ * M ^ m) := by simp
    calc ((m + 1).factorial : ℝ)⁻¹ * ‖∑ p ∈ Finset.range (m + 1), At ^ (m - p) * B * At ^ p‖
        ≤ ((m + 1).factorial : ℝ)⁻¹ * ((m + 1 : ℝ) * (‖B‖ * M ^ m)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ‖B‖ * (M ^ m / (m.factorial : ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          push_cast
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          field_simp [hm1, hmf]
  rw [(traceMulCLM B).map_tsum hsumm_mat]
  -- Orthogonal diagonalization of `At` by `U`
  have hU_mul : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hAt.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUT_mul : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hAt.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : At = U * Matrix.diagonal hAt.eigenvalues * Uᵀ := by
    have h := hAt.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using h
  have hAt_pow : ∀ k : ℕ, At ^ k = U * Matrix.diagonal (fun i => hAt.eigenvalues i ^ k) * Uᵀ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      have hdiag1 : Matrix.diagonal (fun _ : n => (1 : ℝ)) = 1 := Matrix.diagonal_one
      rw [hdiag1, Matrix.mul_one, hU_mul]
    | succ k ih =>
      conv_lhs => rw [pow_succ, ih, hspec]
      calc U * Matrix.diagonal (fun i => hAt.eigenvalues i ^ k) * Uᵀ *
              (U * Matrix.diagonal hAt.eigenvalues * Uᵀ)
          = U * Matrix.diagonal (fun i => hAt.eigenvalues i ^ k) * (Uᵀ * U) *
              Matrix.diagonal hAt.eigenvalues * Uᵀ := by simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => hAt.eigenvalues i ^ k) * Matrix.diagonal hAt.eigenvalues) * Uᵀ := by
              rw [hUT_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => hAt.eigenvalues i ^ (k + 1)) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hfn : (fun i => hAt.eigenvalues i ^ k * hAt.eigenvalues i) =
                  (fun i => hAt.eigenvalues i ^ (k + 1)) := funext fun i => (pow_succ _ _).symm
              rw [hfn]
  have hC_symm : Cᵀ = C := by
    have hBt : Bᵀ = B := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
    dsimp [C]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hBt, Matrix.mul_assoc]
  have htr_term : ∀ (a b : ℕ),
      Matrix.trace (At ^ a * B * At ^ b * B) =
      ∑ i : n, ∑ j : n, (C i j) ^ 2 * (hAt.eigenvalues i ^ a * hAt.eigenvalues j ^ b) := fun a b => by
    rw [hAt_pow a, hAt_pow b]
    have hcyc : Matrix.trace (U * Matrix.diagonal (fun i => hAt.eigenvalues i ^ a) * Uᵀ * B *
        (U * Matrix.diagonal (fun i => hAt.eigenvalues i ^ b) * Uᵀ) * B) =
        Matrix.trace (Matrix.diagonal (fun i => hAt.eigenvalues i ^ a) * C *
          Matrix.diagonal (fun i => hAt.eigenvalues i ^ b) * C) := by
      calc Matrix.trace (U * Matrix.diagonal (fun i => hAt.eigenvalues i ^ a) * Uᵀ * B *
              (U * Matrix.diagonal (fun i => hAt.eigenvalues i ^ b) * Uᵀ) * B)
          = Matrix.trace (U * (Matrix.diagonal (fun i => hAt.eigenvalues i ^ a) * (Uᵀ * B * U) *
              Matrix.diagonal (fun i => hAt.eigenvalues i ^ b) * Uᵀ * B)) := by
                simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((Matrix.diagonal (fun i => hAt.eigenvalues i ^ a) * (Uᵀ * B * U) *
              Matrix.diagonal (fun i => hAt.eigenvalues i ^ b) * Uᵀ * B) * U) :=
                Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Matrix.diagonal (fun i => hAt.eigenvalues i ^ a) * C *
              Matrix.diagonal (fun i => hAt.eigenvalues i ^ b) * C) := by
                dsimp [C]; simp only [Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hCji : C j i = C i j := by
      have := congrFun (congrFun hC_symm i) j
      simpa [Matrix.transpose_apply] using this
    rw [hCji]; ring
  have hterm_m : ∀ m : ℕ,
      traceMulCLM B (((m + 1).factorial : ℝ)⁻¹ •
        ∑ p ∈ Finset.range (m + 1), At ^ (m - p) * B * At ^ p) =
      ∑ i : n, ∑ j : n, (C i j) ^ 2 *
        (((m + 1).factorial : ℝ)⁻¹ * ∑ p ∈ Finset.range (m + 1),
          hAt.eigenvalues i ^ (m - p) * hAt.eigenvalues j ^ p) := fun m => by
    simp only [traceMulCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    simp_rw [htr_term]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; ring
  simp_rw [hterm_m]
  have hs_pair : ∀ i j : n,
      Summable (fun m : ℕ => (C i j) ^ 2 *
        (((m + 1).factorial : ℝ)⁻¹ * ∑ p ∈ Finset.range (m + 1),
          hAt.eigenvalues i ^ (m - p) * hAt.eigenvalues j ^ p)) :=
    fun i j => (summable_expDivDiff (hAt.eigenvalues i) (hAt.eigenvalues j)).mul_left _
  rw [Summable.tsum_finsetSum (fun i _ => summable_sum fun j _ => hs_pair i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Summable.tsum_finsetSum (fun j _ => hs_pair i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tsum_mul_left]; rfl

/-- Helper: trace of `exp(A) * X` expressed in the eigenbasis of symmetric `A`. -/
private lemma trace_exp_mul_eq_sum_eigenbasis {A X : Matrix n n ℝ} (hA : A.IsHermitian) :
    let U : Matrix n n ℝ := hA.eigenvectorUnitary
    Matrix.trace (NormedSpace.exp A * X) =
      ∑ i : n, Real.exp (hA.eigenvalues i) * (Uᵀ * X * U) i i := by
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
  have hexp : NormedSpace.exp A = U * Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * Uᵀ := by
    let uUnit : (Matrix n n ℝ)ˣ := ⟨U, Uᵀ, hU_mul, hUT_mul⟩
    have h1 : A = (uUnit : Matrix n n ℝ) * Matrix.diagonal hA.eigenvalues * (↑uUnit⁻¹ : Matrix n n ℝ) := hspec
    conv_lhs => rw [h1]
    rw [Matrix.exp_units_conj, Matrix.exp_diagonal]
    congr 2; ext i j
    simp [Matrix.diagonal_apply, Real.exp_eq_exp_ℝ]
  rw [hexp]
  calc Matrix.trace (U * Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * Uᵀ * X)
      = Matrix.trace (U * (Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * (Uᵀ * X))) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * (Uᵀ * X)) * U) :=
          Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * (Uᵀ * X * U)) := by
          simp only [Matrix.mul_assoc]
    _ = ∑ i : n, Real.exp (hA.eigenvalues i) * (Uᵀ * X * U) i i := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]

/-- Diagonal lower bound on `hessianVal` (gives log-partition convexity / Peierls–Bogoliubov). -/
private lemma hessianVal_ge_diag {At : Matrix n n ℝ} (hAt : At.IsHermitian) (B : Matrix n n ℝ) :
    let U : Matrix n n ℝ := hAt.eigenvectorUnitary
    let C : Matrix n n ℝ := Uᵀ * B * U
    ∑ i : n, Real.exp (hAt.eigenvalues i) * (C i i) ^ 2 ≤ hessianVal hAt B := by
  intro U C
  unfold hessianVal
  refine Finset.sum_le_sum fun i _ => ?_
  have hdiag : Real.exp (hAt.eigenvalues i) * (C i i) ^ 2 =
      (C i i) ^ 2 * expDivDiff (hAt.eigenvalues i) (hAt.eigenvalues i) := by
    rw [expDivDiff_self]; ring
  rw [hdiag]
  exact Finset.single_le_sum (fun j _ => mul_nonneg (sq_nonneg _) (expDivDiff_pos _ _).le)
    (Finset.mem_univ i)

/-- Arithmetic-mean upper bound on `hessianVal`: `hessianVal hAt B ≤ Tr(exp(At) * B^2)`. -/
private lemma hessianVal_le_trace_sq {At B : Matrix n n ℝ}
    (hAt : At.IsHermitian) (hB : B.IsHermitian) :
    hessianVal hAt B ≤ Matrix.trace (NormedSpace.exp At * (B * B)) := by
  let U : Matrix n n ℝ := hAt.eigenvectorUnitary
  let C : Matrix n n ℝ := Uᵀ * B * U
  have hU_mul : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hAt.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hC_symm : Cᵀ = C := by
    have hBt : Bᵀ = B := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
    dsimp [C]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hBt, Matrix.mul_assoc]
  have h1 : hessianVal hAt B ≤ ∑ i : n, ∑ j : n,
      (C i j) ^ 2 * ((Real.exp (hAt.eigenvalues i) + Real.exp (hAt.eigenvalues j)) / 2) := by
    unfold hessianVal
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (expDivDiff_le_avg _ _) (sq_nonneg _)
  have h2 : ∑ i : n, ∑ j : n,
      (C i j) ^ 2 * ((Real.exp (hAt.eigenvalues i) + Real.exp (hAt.eigenvalues j)) / 2) =
      ∑ i : n, Real.exp (hAt.eigenvalues i) * (∑ j : n, (C i j) ^ 2) := by
    have hsplit : ∀ i j : n,
        (C i j) ^ 2 * ((Real.exp (hAt.eigenvalues i) + Real.exp (hAt.eigenvalues j)) / 2) =
        (1 / 2 : ℝ) * (Real.exp (hAt.eigenvalues i) * (C i j) ^ 2) +
        (1 / 2 : ℝ) * (Real.exp (hAt.eigenvalues j) * (C i j) ^ 2) := fun i j => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : ∑ i : n, ∑ j : n, (1 / 2 : ℝ) * (Real.exp (hAt.eigenvalues j) * (C i j) ^ 2) =
        ∑ i : n, ∑ j : n, (1 / 2 : ℝ) * (Real.exp (hAt.eigenvalues i) * (C i j) ^ 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hCji : C j i = C i j := by
        have := congrFun (congrFun hC_symm i) j
        simpa [Matrix.transpose_apply] using this
      rw [hCji]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ i : n, Real.exp (hAt.eigenvalues i) * (∑ j : n, (C i j) ^ 2) =
      Matrix.trace (NormedSpace.exp At * (B * B)) := by
    rw [trace_exp_mul_eq_sum_eigenbasis (X := B * B) hAt]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hCC : Uᵀ * (B * B) * U = C * C := by
      dsimp [C]
      calc Uᵀ * (B * B) * U = Uᵀ * B * (1 : Matrix n n ℝ) * B * U := by simp [Matrix.mul_assoc]
        _ = Uᵀ * B * (U * Uᵀ) * B * U := by rw [hU_mul]
        _ = (Uᵀ * B * U) * (Uᵀ * B * U) := by simp [Matrix.mul_assoc]
    rw [hCC, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hCji : C j i = C i j := by
      have := congrFun (congrFun hC_symm i) j
      simpa [Matrix.transpose_apply] using this
    rw [hCji, sq]
  linarith

set_option backward.isDefEq.respectTransparency false in
/-- **Master Second-Derivative Bounds on `g(t) = log Tr(exp(-b (H₀ + t V)))`**:
for any nonempty finite-dimensional real symmetric `H₀, V` and `b : ℝ`:
1. `g` is globally **convex** on `ℝ`, yielding the Peierls–Bogoliubov lower tangent:
   `log Z(H₀ + δ V, b) ≥ log Z(H₀, b) - b δ μ` for all `δ ∈ ℝ`.
2. If `0 ⪯ V ⪯ R • I` (`0 ≤ v ⬝ᵥ V *ᵥ v ≤ R * (v ⬝ᵥ v)` for all `v`), then `g''(t) ≤ b^2 R^2 / 4`
   everywhere on `ℝ`, yielding the global quadratic upper bound:
   `log Z(H₀ + δ V, b) ≤ log Z(H₀, b) - b δ μ + (b^2 R^2 / 8) δ^2` for all `δ ∈ ℝ`! -/
theorem log_matZ_tangent_and_quad_bounds [Nonempty n]
    {H₀ V : Matrix n n ℝ} (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian) (b : ℝ)
    {R : ℝ} (hV_lo : ∀ v : n → ℝ, 0 ≤ dotProduct v (V *ᵥ v))
    (hV_hi : ∀ v : n → ℝ, dotProduct v (V *ᵥ v) ≤ R * dotProduct v v) :
    let μ : ℝ := Matrix.trace (NormedSpace.exp ((-b) • H₀) * V) / matZ H₀ hH₀ b
    (∀ δ : ℝ, ∀ hHδ : (H₀ + δ • V).IsHermitian,
      Real.log (matZ H₀ hH₀ b) - b * δ * μ ≤ Real.log (matZ (H₀ + δ • V) hHδ b)) ∧
    (∀ δ : ℝ, ∀ hHδ : (H₀ + δ • V).IsHermitian,
      Real.log (matZ (H₀ + δ • V) hHδ b) ≤
        Real.log (matZ H₀ hH₀ b) - b * δ * μ + (b ^ 2 * R ^ 2 / 8) * δ ^ 2) := by
  intro μ
  set A : Matrix n n ℝ := (-b) • H₀
  set B : Matrix n n ℝ := (-b) • V
  have hsmul_herm : ∀ {M : Matrix n n ℝ} (hM : M.IsHermitian) (c : ℝ), (c • M).IsHermitian := by
    intro M hM c
    have hMt : Mᵀ = M := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, hMt]
  have hA : A.IsHermitian := hsmul_herm hH₀ (-b)
  have hB : B.IsHermitian := hsmul_herm hV (-b)
  have hAt_herm : ∀ t : ℝ, (A + t • B).IsHermitian := fun t => hA.add (hsmul_herm hB t)
  have hHδ_herm : ∀ t : ℝ, (H₀ + t • V).IsHermitian := fun t => hH₀.add (hsmul_herm hV t)
  let F : ℝ → ℝ := fun t => Matrix.trace (NormedSpace.exp (A + t • B))
  let F' : ℝ → ℝ := fun t => Matrix.trace (NormedSpace.exp (A + t • B) * B)
  let g : ℝ → ℝ := fun t => Real.log (F t)
  let g' : ℝ → ℝ := fun t => F' t / F t
  have hF_eq_matZ : ∀ t : ℝ, ∀ hHδ : (H₀ + t • V).IsHermitian, F t = matZ (H₀ + t • V) hHδ b := by
    intro t hHδ
    dsimp [F]
    have hsmul : A + t • B = (-b) • (H₀ + t • V) := by
      dsimp [A, B]; rw [smul_add, smul_comm]
    rw [hsmul, trace_exp_eq_matZ (H₀ + t • V) hHδ b]
  have hF_pos : ∀ t : ℝ, 0 < F t := fun t => by
    rw [hF_eq_matZ t (hHδ_herm t)]
    exact matZ_pos (H₀ + t • V) (hHδ_herm t) b
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t => hasDerivAt_trace_exp_add_smul A B t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t =>
    (hF_deriv t).log (hF_pos t).ne'
  -- Express second derivative `F''(t)` and prove `0 ≤ g''(t) ≤ b^2 R^2 / 4`
  let F'' : ℝ → ℝ := fun t => hessianVal (hAt_herm t) B
  have hF'_deriv : ∀ t : ℝ, HasDerivAt F' (F'' t) t := fun t =>
    hasDerivAt_trace_exp_mul_symm hB t (hAt_herm t)
  let g'' : ℝ → ℝ := fun t => (F'' t * F t - F' t ^ 2) / (F t) ^ 2
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t => by
    have h := (hF'_deriv t).fun_div (hF_deriv t) (hF_pos t).ne'
    simpa [g', g'', sq] using h
  -- First, prove `0 ≤ g''(t)` for all `t`
  have hg''_nonneg : ∀ t : ℝ, 0 ≤ g'' t := fun t => by
    dsimp [g'']
    refine div_nonneg ?_ (sq_nonneg _)
    let hAt := hAt_herm t
    let U : Matrix n n ℝ := hAt.eigenvectorUnitary
    let C : Matrix n n ℝ := Uᵀ * B * U
    have hF_sum : F t = ∑ i : n, Real.exp (hAt.eigenvalues i) := by
      have h1 := trace_exp_mul_eq_sum_eigenbasis (X := (1 : Matrix n n ℝ)) hAt
      have hUTU : (hAt.eigenvectorUnitary : Matrix n n ℝ)ᵀ * (hAt.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
        have h := Unitary.coe_star_mul_self hAt.eigenvectorUnitary
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
      simpa [F, Matrix.mul_one, hUTU] using h1
    have hF'_sum : F' t = ∑ i : n, Real.exp (hAt.eigenvalues i) * C i i := by
      simpa [F', C, U] using trace_exp_mul_eq_sum_eigenbasis (X := B) hAt
    have hF''_ge : ∑ i : n, Real.exp (hAt.eigenvalues i) * (C i i) ^ 2 ≤ F'' t :=
      hessianVal_ge_diag hAt B
    -- Cauchy-Schwarz: `(∑ e_i C_ii)^2 ≤ (∑ e_i) * (∑ e_i C_ii^2)`
    have hcs : (∑ i : n, Real.exp (hAt.eigenvalues i) * C i i) ^ 2 ≤
        (∑ i : n, Real.exp (hAt.eigenvalues i)) * (∑ i : n, Real.exp (hAt.eigenvalues i) * (C i i) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
        (fun i => Real.sqrt (Real.exp (hAt.eigenvalues i)))
        (fun i => Real.sqrt (Real.exp (hAt.eigenvalues i)) * C i i)
      have hL : ∑ i : n, Real.sqrt (Real.exp (hAt.eigenvalues i)) *
          (Real.sqrt (Real.exp (hAt.eigenvalues i)) * C i i) =
          ∑ i : n, Real.exp (hAt.eigenvalues i) * C i i :=
        Finset.sum_congr rfl fun i _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (Real.exp_pos _).le]
      have hR1 : ∑ i : n, Real.sqrt (Real.exp (hAt.eigenvalues i)) ^ 2 =
          ∑ i : n, Real.exp (hAt.eigenvalues i) :=
        Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Real.exp_pos _).le
      have hR2 : ∑ i : n, (Real.sqrt (Real.exp (hAt.eigenvalues i)) * C i i) ^ 2 =
          ∑ i : n, Real.exp (hAt.eigenvalues i) * (C i i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (Real.exp_pos _).le]
      rw [hL, hR1, hR2] at h
      exact h
    rw [hF'_sum]
    have hFt_pos : 0 < F t := hF_pos t
    have h1 : (∑ i : n, Real.exp (hAt.eigenvalues i) * C i i) ^ 2 ≤
        F t * (∑ i : n, Real.exp (hAt.eigenvalues i) * (C i i) ^ 2) := by rwa [← hF_sum] at hcs
    have h2 : F t * (∑ i : n, Real.exp (hAt.eigenvalues i) * (C i i) ^ 2) ≤ F t * F'' t :=
      mul_le_mul_of_nonneg_left hF''_ge hFt_pos.le
    linarith
  -- Second, prove `g''(t) ≤ b^2 * R^2 / 4` for all `t`
  have hg''_le : ∀ t : ℝ, g'' t ≤ b ^ 2 * R ^ 2 / 4 := fun t => by
    let hAt := hAt_herm t
    let U : Matrix n n ℝ := hAt.eigenvectorUnitary
    let C : Matrix n n ℝ := Uᵀ * B * U
    have hU_mul : U * Uᵀ = 1 := by
      have h := Unitary.coe_mul_star_self hAt.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hUT_mul : Uᵀ * U = 1 := by
      have h := Unitary.coe_star_mul_self hAt.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hC_symm : Cᵀ = C := by
      have hBt : Bᵀ = B := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
      dsimp [C]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hBt, Matrix.mul_assoc]
    -- Upper bound `F''(t) ≤ Tr(exp(At) * B^2)`
    have hF''_le : F'' t ≤ Matrix.trace (NormedSpace.exp (A + t • B) * (B * B)) :=
      hessianVal_le_trace_sq hAt hB
    -- Shift to `W = V - (R / 2) • 1` so `W^2 ⪯ (R / 2)^2 • 1`
    set W : Matrix n n ℝ := V - (R / 2 : ℝ) • (1 : Matrix n n ℝ)
    have hW_herm : W.IsHermitian := by
      refine hV.sub ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; simp
    have hW_eig_sq : ∀ k : n, (hW_herm.eigenvalues k) ^ 2 ≤ (R / 2) ^ 2 := fun k => by
      let u : n → ℝ := (hW_herm.eigenvectorBasis k).ofLp
      have hu1 : dotProduct u u = 1 := by
        have h := hW_herm.eigenvectorBasis.orthonormal.1 k
        have hsq : ‖hW_herm.eigenvectorBasis k‖ ^ 2 = 1 := by rw [h, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [u, dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
      have hWu : dotProduct u (W *ᵥ u) = hW_herm.eigenvalues k := by
        rw [hW_herm.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hu1, mul_one]
      have hVu_lo := hV_lo u
      have hVu_hi := hV_hi u
      rw [hu1, mul_one] at hVu_hi
      have hshift : dotProduct u (W *ᵥ u) = dotProduct u (V *ᵥ u) - R / 2 := by
        dsimp [W]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, hu1, mul_one]
      have hlo' : -(R / 2) ≤ hW_herm.eigenvalues k := by linarith
      have hhi' : hW_herm.eigenvalues k ≤ R / 2 := by linarith
      nlinarith
    -- For any unit vector `u`, `u ⬝ᵥ (W * W) *ᵥ u ≤ (R / 2)^2`
    have hW2_quad : ∀ u : n → ℝ, dotProduct u u = 1 →
        dotProduct u ((W * W) *ᵥ u) ≤ (R / 2) ^ 2 := fun u hu1 => by
      have hWt : Wᵀ = W := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hW_herm
      have hnorm_eq : dotProduct u ((W * W) *ᵥ u) = dotProduct (W *ᵥ u) (W *ᵥ u) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose, hWt]
      rw [hnorm_eq, dotProduct_self_eq_sum_sq W hW_herm (W *ᵥ u)]
      have hcoord : ∀ k : n,
          dotProduct (hW_herm.eigenvectorBasis k).ofLp (W *ᵥ u) =
          hW_herm.eigenvalues k * dotProduct (hW_herm.eigenvectorBasis k).ofLp u := fun k => by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hWt, hW_herm.mulVec_eigenvectorBasis k,
          smul_dotProduct, smul_eq_mul]
      simp_rw [hcoord, mul_pow]
      calc ∑ k : n, hW_herm.eigenvalues k ^ 2 * (dotProduct (hW_herm.eigenvectorBasis k).ofLp u) ^ 2
          ≤ ∑ k : n, (R / 2) ^ 2 * (dotProduct (hW_herm.eigenvectorBasis k).ofLp u) ^ 2 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hW_eig_sq k) (sq_nonneg _)
        _ = (R / 2) ^ 2 * ∑ k : n, (dotProduct (hW_herm.eigenvectorBasis k).ofLp u) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = (R / 2) ^ 2 := by rw [← dotProduct_self_eq_sum_sq W hW_herm u, hu1, mul_one]
    -- Hence `Tr(exp(At) * W^2) ≤ (R / 2)^2 * F(t)`
    have htrW2 : Matrix.trace (NormedSpace.exp (A + t • B) * (W * W)) ≤ (R / 2) ^ 2 * F t := by
      rw [trace_exp_mul_eq_sum_eigenbasis (X := W * W) hAt]
      have hF_sum : F t = ∑ i : n, Real.exp (hAt.eigenvalues i) := by
        have h1 := trace_exp_mul_eq_sum_eigenbasis (X := (1 : Matrix n n ℝ)) hAt
        simpa [F, U, Matrix.mul_one, hUT_mul] using h1
      rw [hF_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm ((R / 2) ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hdiag_eq : (Uᵀ * (W * W) * U) i i =
          dotProduct (hAt.eigenvectorBasis i).ofLp ((W * W) *ᵥ (hAt.eigenvectorBasis i).ofLp) := by
        have hM : ∀ M : Matrix n n ℝ,
            (Uᵀ * M * U) i i = dotProduct (hAt.eigenvectorBasis i).ofLp (M *ᵥ (hAt.eigenvectorBasis i).ofLp) := fun M => by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have hj : U j i = (hAt.eigenvectorBasis i).ofLp j := hAt.eigenvectorUnitary_apply j i
          have hk : U k i = (hAt.eigenvectorBasis i).ofLp k := hAt.eigenvectorUnitary_apply k i
          rw [hj, hk]; ring
        exact hM (W * W)
      rw [hdiag_eq]
      refine hW2_quad (hAt.eigenvectorBasis i).ofLp ?_
      have h := hAt.eigenvectorBasis.orthonormal.1 i
      have hsq : ‖hAt.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
    -- Variance identity: `Tr(E * B^2) * F - (Tr(E * B))^2 = b^2 * (Tr(E * W^2) * F - (Tr(E * W))^2)`
    set E := NormedSpace.exp (A + t • B)
    have hV_eq : V = W + (R / 2 : ℝ) • (1 : Matrix n n ℝ) := by dsimp [W]; abel
    have hB_eq : B = (-b) • W + (-b * (R / 2)) • (1 : Matrix n n ℝ) := by
      dsimp [B]; rw [hV_eq, smul_add, smul_smul]
    have htrB : F' t = (-b) * Matrix.trace (E * W) + (-b * (R / 2)) * F t := by
      dsimp [F', F, E]
      rw [hB_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have htrB2 : Matrix.trace (E * (B * B)) =
        b ^ 2 * Matrix.trace (E * (W * W)) +
        2 * (b ^ 2 * (R / 2)) * Matrix.trace (E * W) +
        (b ^ 2 * (R / 2) ^ 2) * F t := by
      have hBB : B * B = (b ^ 2) • (W * W) + (2 * (b ^ 2 * (R / 2))) • W +
          (b ^ 2 * (R / 2) ^ 2) • (1 : Matrix n n ℝ) := by
        rw [hB_eq]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, smul_smul]
        ext i j; simp; ring
      dsimp [F, E]
      rw [hBB, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hvar_id : Matrix.trace (E * (B * B)) * F t - (F' t) ^ 2 =
        b ^ 2 * (Matrix.trace (E * (W * W)) * F t - (Matrix.trace (E * W)) ^ 2) := by
      rw [htrB, htrB2]; ring
    have hFt_pos : 0 < F t := hF_pos t
    have hnum_le : F'' t * F t - (F' t) ^ 2 ≤ (b ^ 2 * R ^ 2 / 4) * (F t) ^ 2 := by
      have h1 : F'' t * F t - (F' t) ^ 2 ≤ Matrix.trace (E * (B * B)) * F t - (F' t) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hF''_le hFt_pos.le
        linarith
      have h2 : Matrix.trace (E * (W * W)) * F t - (Matrix.trace (E * W)) ^ 2 ≤
          (R / 2) ^ 2 * (F t) ^ 2 := by
        have hsq : 0 ≤ (Matrix.trace (E * W)) ^ 2 := sq_nonneg _
        have hmul := mul_le_mul_of_nonneg_right htrW2 hFt_pos.le
        nlinarith
      have h3 : b ^ 2 * (Matrix.trace (E * (W * W)) * F t - (Matrix.trace (E * W)) ^ 2) ≤
          b ^ 2 * ((R / 2) ^ 2 * (F t) ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg b)
      rw [hvar_id] at h1
      linarith
    dsimp [g'']
    exact (div_le_iff₀ (sq_pos_of_pos hFt_pos)).mpr hnum_le
  -- Now integrate `0 ≤ g''(t) ≤ b^2 R^2 / 4` cleanly via monotonicity of derivatives!
  have hg0 : g 0 = Real.log (matZ H₀ hH₀ b) := by
    dsimp [g]
    have h0 : F 0 = matZ H₀ hH₀ b := by
      have h := hF_eq_matZ 0 (by simpa using hH₀)
      simpa using h
    rw [h0]
  have hg'0 : g' 0 = -b * μ := by
    dsimp [g', F', μ]
    have h0 : F 0 = matZ H₀ hH₀ b := by
      have h := hF_eq_matZ 0 (by simpa using hH₀)
      simpa using h
    rw [h0]
    simp only [zero_smul, add_zero, A, B, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  -- Helper: if `ψ 0 = 0`, `ψ' 0 = 0`, and `∀ t, 0 ≤ ψ'' t`, then `∀ δ, 0 ≤ ψ δ`.
  have hzero_le_of_deriv2_nonneg :
      ∀ (ψ ψ' ψ'' : ℝ → ℝ),
        ψ 0 = 0 → ψ' 0 = 0 →
        (∀ t, HasDerivAt ψ (ψ' t) t) →
        (∀ t, HasDerivAt ψ' (ψ'' t) t) →
        (∀ t, 0 ≤ ψ'' t) →
        ∀ δ : ℝ, 0 ≤ ψ δ := by
    intro ψ ψ' ψ'' hψ0 hψ'0 h1 h2 hnn δ
    have hψ'_mono : Monotone ψ' :=
      monotone_of_deriv_nonneg (fun t => (h2 t).differentiableAt)
        (fun t => by rw [(h2 t).deriv]; exact hnn t)
    rcases le_total 0 δ with hδ | hδ
    · have hmono : MonotoneOn ψ (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (h1 t).continuousAt.continuousWithinAt)
          (fun t _ => (h1 t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(h1 t).deriv, ← hψ'0]
            exact hψ'_mono (le_of_lt (by simpa using ht)))
      simpa [hψ0] using hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hδ hδ
    · have hanti : AntitoneOn ψ (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun t _ => (h1 t).continuousAt.continuousWithinAt)
          (fun t _ => (h1 t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(h1 t).deriv, ← hψ'0]
            exact hψ'_mono (le_of_lt (by simpa using ht)))
      simpa [hψ0] using hanti hδ (by simp : (0 : ℝ) ∈ Set.Iic 0) hδ
  constructor
  · intro δ hHδ
    have hnonneg := hzero_le_of_deriv2_nonneg
      (fun t => g t - g 0 - g' 0 * t)
      (fun t => g' t - g' 0)
      g''
      (by ring) (by ring)
      (fun t => by
        have ha := (hg_deriv t).fun_sub (hasDerivAt_const t (g 0))
        have hb := (hasDerivAt_id t).const_mul (g' 0)
        simpa using ha.fun_sub hb)
      (fun t => by simpa using (hg'_deriv t).fun_sub (hasDerivAt_const t (g' 0)))
      hg''_nonneg δ
    have hgδ : g δ = Real.log (matZ (H₀ + δ • V) hHδ b) := by
      dsimp [g]; rw [hF_eq_matZ δ hHδ]
    rw [hgδ, hg0, hg'0] at hnonneg
    linarith
  · intro δ hHδ
    have hnonneg := hzero_le_of_deriv2_nonneg
      (fun t => (b ^ 2 * R ^ 2 / 8) * t ^ 2 - (g t - g 0 - g' 0 * t))
      (fun t => (b ^ 2 * R ^ 2 / 4) * t - (g' t - g' 0))
      (fun t => b ^ 2 * R ^ 2 / 4 - g'' t)
      (by ring) (by ring)
      (fun t => by
        have hq : HasDerivAt (fun s => (b ^ 2 * R ^ 2 / 8) * s ^ 2) ((b ^ 2 * R ^ 2 / 4) * t) t := by
          have h := (hasDerivAt_pow 2 t).const_mul (b ^ 2 * R ^ 2 / 8)
          exact h.congr_deriv (by ring)
        have ha := (hg_deriv t).fun_sub (hasDerivAt_const t (g 0))
        have hb := (hasDerivAt_id t).const_mul (g' 0)
        simpa using hq.fun_sub (ha.fun_sub hb))
      (fun t => by
        have hl : HasDerivAt (fun s => (b ^ 2 * R ^ 2 / 4) * s) (b ^ 2 * R ^ 2 / 4) t := by
          simpa using (hasDerivAt_id t).const_mul (b ^ 2 * R ^ 2 / 4)
        simpa using hl.fun_sub ((hg'_deriv t).fun_sub (hasDerivAt_const t (g' 0))))
      (fun t => sub_nonneg.mpr (hg''_le t)) δ
    have hgδ : g δ = Real.log (matZ (H₀ + δ • V) hHδ b) := by
      dsimp [g]; rw [hF_eq_matZ δ hHδ]
    rw [hgδ, hg0, hg'0] at hnonneg
    linarith

end LogPartitionCalculus

/-! ## Section 3: 12-Term Pure-Rational Exponential Bracket (`decide +kernel` Ready) -/

section RationalExpBracket

/-- 12-term Taylor lower polynomial for `exp(x)` on `x ≥ 0`: `∑_{j=0}^{11} x^j / j!`. -/
def expLower12 (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 12, x ^ j / (j.factorial : ℚ)

/-- 12-term Taylor upper polynomial for `exp(x)` on `0 ≤ x ≤ 1`: `expLower12 x + 13 x^{12} / (12 * 12!)`. -/
def expUpper12 (x : ℚ) : ℚ :=
  expLower12 x + x ^ 12 * 13 / ((Nat.factorial 12 : ℚ) * 12)

lemma expLower12_le_exp {x : ℚ} (hx : 0 ≤ x) : (expLower12 x : ℝ) ≤ Real.exp (x : ℝ) := by
  unfold expLower12
  push_cast
  exact Real.sum_le_exp_of_nonneg (by exact_mod_cast hx) 12

lemma exp_le_expUpper12 {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x : ℝ) ≤ (expUpper12 x : ℝ) := by
  unfold expUpper12 expLower12
  push_cast
  have h := Real.exp_bound' (x := (x : ℝ)) (by exact_mod_cast hx0) (by exact_mod_cast hx1)
    (n := 12) (by norm_num)
  norm_num at h ⊢
  linarith

/-- Rational witness for `√(-log(1 - p)) ≤ u`: check `(1 - p) * expLower12(u^2) ≥ 1`. -/
theorem sqrt_neg_log_le_of_expLower12 {p u : ℚ} {S : ℝ}
    (hp1 : p < 1) (hu0 : (0 : ℚ) ≤ u)
    (hS_ge : 1 - (p : ℝ) ≤ S)
    (hcheck : (1 : ℚ) ≤ (1 - p) * expLower12 (u ^ 2)) :
    Real.sqrt (-Real.log S) ≤ (u : ℝ) := by
  have hp1_R : (0 : ℝ) < 1 - (p : ℝ) := by exact_mod_cast sub_pos.mpr hp1
  have hS_pos : 0 < S := lt_of_lt_of_le hp1_R hS_ge
  have hL_le : ((expLower12 (u ^ 2) : ℚ) : ℝ) ≤ Real.exp ((u : ℝ) ^ 2) := by
    have h := expLower12_le_exp (x := u ^ 2) (sq_nonneg u)
    push_cast at h; exact h
  have hprod : (1 : ℝ) ≤ S * Real.exp ((u : ℝ) ^ 2) := by
    have hc : (1 : ℝ) ≤ (1 - (p : ℝ)) * (expLower12 (u ^ 2) : ℝ) := by exact_mod_cast hcheck
    have h1 : (1 - (p : ℝ)) * (expLower12 (u ^ 2) : ℝ) ≤ S * Real.exp ((u : ℝ) ^ 2) :=
      mul_le_mul hS_ge hL_le
        (by
          have : (0 : ℝ) < (expLower12 (u ^ 2) : ℝ) := by
            have h1' : (0 : ℝ) < (1 - (p : ℝ)) * (expLower12 (u ^ 2) : ℝ) := by linarith
            exact pos_of_mul_pos_right h1' hp1_R.le
          exact this.le)
        hS_pos.le
    linarith
  have hlog : -Real.log S ≤ (u : ℝ) ^ 2 := by
    have hinv : Real.exp (-((u : ℝ) ^ 2)) ≤ S := by
      rw [Real.exp_neg]
      have hpos := Real.exp_pos ((u : ℝ) ^ 2)
      rw [inv_le_iff_one_le_mul₀ hpos]
      linarith
    have hlog_le := Real.log_le_log (Real.exp_pos _) hinv
    rw [Real.log_exp] at hlog_le
    linarith
  have hsqrt := Real.sqrt_le_sqrt hlog
  rwa [Real.sqrt_sq (by exact_mod_cast hu0)] at hsqrt

/-- Rational witness for `1 - S' ≤ P` from `√(-log S') ≤ w` (`0 ≤ w^2 ≤ 1`):
check `(1 - P) * expUpper12(w^2) ≤ 1`. -/
theorem spatial_defect_le_of_expUpper12 {w P : ℚ} {S' : ℝ}
    (hS'_pos : 0 < S') (hS'_le1 : S' ≤ 1)
    (hw0 : (0 : ℚ) ≤ w) (hw2_le1 : w ^ 2 ≤ 1)
    (hsqrt_le : Real.sqrt (-Real.log S') ≤ (w : ℝ))
    (hcheck : (1 - P) * expUpper12 (w ^ 2) ≤ 1) :
    1 - S' ≤ (P : ℝ) := by
  have hnn : 0 ≤ -Real.log S' := by
    have := Real.log_nonpos hS'_pos.le hS'_le1; linarith
  have hlog_le : -Real.log S' ≤ (w : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt hnn] at hsq
  have hU_ge : Real.exp ((w : ℝ) ^ 2) ≤ (expUpper12 (w ^ 2) : ℝ) := by
    have h := exp_le_expUpper12 (x := w ^ 2) (sq_nonneg w) hw2_le1
    push_cast at h; exact h
  have hexp_le : S'⁻¹ ≤ (expUpper12 (w ^ 2) : ℝ) := by
    have h1 : Real.exp (-Real.log S') ≤ Real.exp ((w : ℝ) ^ 2) := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_neg, Real.exp_log hS'_pos] at h1
    exact h1.trans hU_ge
  have hU_pos : (0 : ℝ) < (expUpper12 (w ^ 2) : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hU_ge
  have hS'_ge : ((expUpper12 (w ^ 2) : ℝ))⁻¹ ≤ S' := by
    have h := inv_anti₀ (inv_pos.mpr hS'_pos) hexp_le
    rwa [inv_inv] at h
  have hP_le : 1 - (P : ℝ) ≤ ((expUpper12 (w ^ 2) : ℝ))⁻¹ := by
    have hc : (1 - (P : ℝ)) * (expUpper12 (w ^ 2) : ℝ) ≤ 1 := by exact_mod_cast hcheck
    rw [← one_div, le_div_iff₀ hU_pos]
    exact hc
  linarith

/-- Rational witness for `1 - (1 + R * exp(x))⁻¹^2 ≤ Q` (`0 ≤ x ≤ 1`, `0 ≤ R`):
check `(1 - Q) * (1 + R * expUpper12 x)^2 ≤ 1`. -/
theorem temporal_defect_le_of_expUpper12 {R x Q : ℚ}
    (hR0 : (0 : ℚ) ≤ R) (hx0 : (0 : ℚ) ≤ x) (hx1 : x ≤ 1)
    (hcheck : (1 - Q) * (1 + R * expUpper12 x) ^ 2 ≤ 1) :
    1 - (1 + (R : ℝ) * Real.exp (x : ℝ))⁻¹ ^ 2 ≤ (Q : ℝ) := by
  have hU_ge : Real.exp (x : ℝ) ≤ (expUpper12 x : ℝ) := exp_le_expUpper12 hx0 hx1
  have hR_R : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR0
  have hden_le : 1 + (R : ℝ) * Real.exp (x : ℝ) ≤ 1 + (R : ℝ) * (expUpper12 x : ℝ) := by
    have := mul_le_mul_of_nonneg_left hU_ge hR_R; linarith
  have hden_pos : 0 < 1 + (R : ℝ) * Real.exp (x : ℝ) := by positivity
  have hUden_pos : 0 < 1 + (R : ℝ) * (expUpper12 x : ℝ) := lt_of_lt_of_le hden_pos hden_le
  have hinv_ge : (1 + (R : ℝ) * (expUpper12 x : ℝ))⁻¹ ^ 2 ≤
      (1 + (R : ℝ) * Real.exp (x : ℝ))⁻¹ ^ 2 :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ hden_pos hden_le) 2
  have hQ_le : 1 - (Q : ℝ) ≤ (1 + (R : ℝ) * (expUpper12 x : ℝ))⁻¹ ^ 2 := by
    have hc : (1 - (Q : ℝ)) * (1 + (R : ℝ) * (expUpper12 x : ℝ)) ^ 2 ≤ 1 := by exact_mod_cast hcheck
    rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos hUden_pos 2)]
    exact hc
  linarith

end RationalExpBracket

end HaldaneD6Transport.MatrixCalculus
