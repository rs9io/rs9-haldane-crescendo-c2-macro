import PurityBootstrap.Spin1Hamiltonian
import PurityBootstrap.IsingMPS
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# In-Lean 4 Pure-Kernel Periodic Spin-1 MPS Variational Energy Engine

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
Date: 2 December 2026

Provides a self-contained, 100% pure-kernel Lean 4 formalization connecting periodic spin-1
Matrix Product States (MPS) directly to the concrete `3^L × 3^L` physical spin-1 Hamiltonian
`H_spin1 L hn D rotI`:

1. **Weight-basis unitary lift (`exists_real_cart_rayleigh_of_sz`)**: lifts the single-site
   unitary `U_cart_to_sz` to `U_ring L` on `Spin1Cfg L`, proves
   `U_ring L * (H_spin1 L hn D rotI).map Complex.ofReal * (U_ring L)ᴴ = (H_sz L hn D).map Complex.ofReal`,
   and splits real/imaginary parts to extract a real Cartesian witness `ψ : Spin1Cfg L → ℝ`
   from any real `S^z`-basis variational witness `φ`.
2. **Periodic Spin-1 MPS Contraction (`spin1_mps_norm_eq_trace`, `spin1_mps_energy_eq_trace`)**:
   generalizes `IsingMPS` to `Fin 3` and arbitrary bond dimension `χ`, proving for all `L ≥ 3`
   and all `D, a ∈ ℝ`:
   - `dotProduct (mpsVec A L) (mpsVec A L) = Matrix.trace ((T_mps A) ^ L)`
   - `dotProduct (mpsVec A L) ((H_sz L hn D).mulVec (mpsVec A L)) + (a * L) * dotProduct (mpsVec A L) (mpsVec A L)`
     `= L * Matrix.trace (B_shifted A D a * (T_mps A) ^ (L - 2))`.
3. **Zero-Square-Root `W`-Symmetry, `χ × χ` Factorized Operator Norm, & Integer `LDLᵀ + Gershgorin`**:
   - Proves `W`-symmetry of `T_mps, O_Heis, E_SzSq, B_shifted` purely from `χ × χ` relations
     `A 1 * W = W * (A 1)ᵀ` and `A 0 * W = -(W * (A 2)ᵀ)`.
   - Proves `Tr(T_mps A ^ 2) = ∑_{s,t} (Tr(A s * A t))^2`.
   - Proves operator-norm bounds on `B_S` via `χ × χ` products `A s * A t` and positive balancing
     weights `p` with zero `χ^2 × χ^2` matrix multiplications.
   - Proves exact integer Cholesky + Gershgorin PSD (`psd_of_int_chol_gersh`) and positive-vector
     weighted `ℓ_∞` bounds (`wSymm_quad_le_of_rowsum`) with zero square roots.
4. **Master Zero-Powering Symmetric Spectral-Envelope Theorem (`symm_spectral_envelope_even`)**:
   from a single singlet + `r_-` degenerate negative-mode deflation with bulk bound `‖S_def‖ ≤ q`,
   proves `0 < Tr(T^L)` and `Tr(B * T^{L-2}) ≤ 0` simultaneously for **all even `L ≥ L₀`** with
   zero matrix powering!
-/

namespace HaldaneMacroBand.Spin1MPS

open scoped BigOperators Matrix Kronecker
open Matrix PurityBootstrap.Spin1Hamiltonian PurityBootstrap.IsingMPS

/-! ## Section 1: Concrete `S^z` Weight-Basis Hamiltonian & Unitary Lift to `H_spin1` -/

/-- Spin-1 `S^z` matrix in the weight basis `(|+1⟩, |0⟩, |-1⟩)`. -/
def Sz_sz : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, -1]

/-- Normalized raising operator `S^+ / √2` in the weight basis (pure `0/1` entries). -/
def Sp_sz : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]

/-- Normalized lowering operator `S^- / √2` in the weight basis (pure `0/1` entries). -/
def Sm_sz : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; 0, 1, 0]

/-- Single-ion anisotropy `(S^z)^2 = diag(1, 0, 1)` in the weight basis. -/
def SzSq_sz : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 1]

/-- Concrete `3^n × 3^n` untwisted spin-1 ring Hamiltonian in the `S^z` weight basis. -/
def H_sz (n : ℕ) (hn : 3 ≤ n) (D : ℝ) : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ :=
  (∑ j : Fin n,
    (singleSite n j Sz_sz * singleSite n (nextSite hn j) Sz_sz +
     singleSite n j Sp_sz * singleSite n (nextSite hn j) Sm_sz +
     singleSite n j Sm_sz * singleSite n (nextSite hn j) Sp_sz)) +
  D • ∑ j : Fin n, singleSite n j SzSq_sz

/-- `n`-site unitary lift `U_cart_to_sz^{\otimes n}` from Cartesian to `S^z` weight basis. -/
noncomputable def U_ring (n : ℕ) : Matrix (Spin1Cfg n) (Spin1Cfg n) ℂ :=
  Matrix.of fun σ τ => ∏ m : Fin n, U_cart_to_sz (σ m) (τ m)

lemma U_ring_conjTranspose (n : ℕ) :
    (U_ring n)ᴴ = Matrix.of fun σ τ => ∏ m : Fin n, U_cart_to_szᴴ (σ m) (τ m) := by
  ext σ τ
  simp [U_ring, Matrix.conjTranspose_apply, map_prod]

lemma U_ring_unitary (n : ℕ) :
    U_ring n * (U_ring n)ᴴ = 1 ∧ (U_ring n)ᴴ * U_ring n = 1 := by
  have hmul : ∀ (A B : Matrix (Fin 3) (Fin 3) ℂ), A * B = 1 →
      (Matrix.of fun σ τ : Spin1Cfg n => ∏ m : Fin n, A (σ m) (τ m)) *
      (Matrix.of fun σ τ : Spin1Cfg n => ∏ m : Fin n, B (σ m) (τ m)) = 1 := by
    intro A B hAB
    ext σ τ
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hps : (∑ ρ : Spin1Cfg n, (∏ m : Fin n, A (σ m) (ρ m)) * (∏ m : Fin n, B (ρ m) (τ m))) =
        ∏ m : Fin n, ∑ x : Fin 3, A (σ m) x * B x (τ m) := by
      have h1 : ∀ ρ : Spin1Cfg n,
          (∏ m : Fin n, A (σ m) (ρ m)) * (∏ m : Fin n, B (ρ m) (τ m)) =
            ∏ m : Fin n, (A (σ m) (ρ m) * B (ρ m) (τ m)) := fun ρ => by
        rw [Finset.prod_mul_distrib]
      rw [Finset.sum_congr rfl fun ρ _ => h1 ρ]
      exact (Fintype.prod_sum (fun (m : Fin n) (x : Fin 3) => A (σ m) x * B x (τ m))).symm
    rw [hps]
    have hentry : ∀ m : Fin n, (∑ x : Fin 3, A (σ m) x * B x (τ m)) = if σ m = τ m then 1 else 0 := fun m => by
      have h := congrFun (congrFun hAB (σ m)) (τ m)
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    simp_rw [hentry]
    by_cases h : σ = τ
    · subst h; simp
    · rw [ite_eq_right_iff.mpr (fun heq => False.elim (h heq))]
      have hex : ∃ m : Fin n, σ m ≠ τ m := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨m, hm⟩
      exact Finset.prod_eq_zero (Finset.mem_univ m) (ite_eq_right_iff.mpr (fun heq => False.elim (hm heq)))
  rw [U_ring_conjTranspose]
  exact ⟨hmul _ _ U_cart_to_sz_unitary.1, hmul _ _ U_cart_to_sz_unitary.2⟩

/-- Complex single-site operator `A` acting on site `j`. -/
def singleSiteC (n : ℕ) (j : Fin n) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Spin1Cfg n) (Spin1Cfg n) ℂ :=
  Matrix.of fun σ τ => if ∀ m : Fin n, m ≠ j → σ m = τ m then A (σ j) (τ j) else 0

lemma singleSite_map_ofReal (n : ℕ) (j : Fin n) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (singleSite n j A).map Complex.ofReal = singleSiteC n j (A.map Complex.ofReal) := by
  ext σ τ
  simp only [Matrix.map_apply, singleSite, singleSiteC, Matrix.of_apply]
  split_ifs <;> simp

lemma U_ring_singleSiteC_conj (n : ℕ) (j : Fin n) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    U_ring n * singleSiteC n j A * (U_ring n)ᴴ = singleSiteC n j (U_cart_to_sz * A * U_cart_to_szᴴ) := by
  have hL : U_ring n * singleSiteC n j A =
      Matrix.of fun σ τ => (U_cart_to_sz * A) (σ j) (τ j) *
        ∏ m ∈ Finset.univ.erase j, U_cart_to_sz (σ m) (τ m) := by
    ext σ τ
    simp only [Matrix.mul_apply, U_ring, singleSiteC, Matrix.of_apply]
    have hsplit : ∀ ρ : Spin1Cfg n,
        (∏ m : Fin n, U_cart_to_sz (σ m) (ρ m)) *
          (if ∀ m, m ≠ j → ρ m = τ m then A (ρ j) (τ j) else 0) =
        if ∀ m, m ≠ j → ρ m = τ m then
          (U_cart_to_sz (σ j) (ρ j) * A (ρ j) (τ j)) *
            ∏ m ∈ Finset.univ.erase j, U_cart_to_sz (σ m) (τ m)
        else 0 := fun ρ => by
      split_ifs with hother
      · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have heq : ∏ m ∈ Finset.univ.erase j, U_cart_to_sz (σ m) (ρ m) =
            ∏ m ∈ Finset.univ.erase j, U_cart_to_sz (σ m) (τ m) :=
          Finset.prod_congr rfl fun m hm => by rw [hother m (Finset.mem_erase.mp hm).1]
        rw [heq]; ring
      · ring
    simp_rw [hsplit]
    let emb : Fin 3 → Spin1Cfg n := fun x => Function.update τ j x
    have hsum : (∑ ρ : Spin1Cfg n,
        if ∀ m, m ≠ j → ρ m = τ m then
          (U_cart_to_sz (σ j) (ρ j) * A (ρ j) (τ j)) *
            ∏ m ∈ Finset.univ.erase j, U_cart_to_sz (σ m) (τ m)
        else 0) =
        ∑ x : Fin 3, (U_cart_to_sz (σ j) x * A x (τ j)) *
          ∏ m ∈ Finset.univ.erase j, U_cart_to_sz (σ m) (τ m) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun ρ _ => ρ j) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro ρ₁ h₁ ρ₂ h₂ hEq
        have h1 := (Finset.mem_filter.mp h₁).2
        have h2 := (Finset.mem_filter.mp h₂).2
        funext m
        by_cases hmj : m = j
        · rw [hmj, hEq]
        · rw [h1 m hmj, h2 m hmj]
      · intro x _
        refine ⟨emb x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m hm => by simp [emb, hm]⟩, ?_⟩
        simp [emb]
      · intro ρ _; rfl
    rw [hsum, ← Finset.sum_mul]
  rw [hL, U_ring_conjTranspose]
  ext σ τ
  change (∑ ρ : Spin1Cfg n,
      ((U_cart_to_sz * A) (σ j) (ρ j) * ∏ m ∈ Finset.univ.erase j, U_cart_to_sz (σ m) (ρ m)) *
        (∏ m : Fin n, U_cart_to_szᴴ (ρ m) (τ m))) =
    if ∀ m : Fin n, m ≠ j → σ m = τ m then ((U_cart_to_sz * A) * U_cart_to_szᴴ) (σ j) (τ j) else 0
  have h1 : ∀ ρ : Spin1Cfg n,
      ((U_cart_to_sz * A) (σ j) (ρ j) * ∏ m ∈ Finset.univ.erase j, U_cart_to_sz (σ m) (ρ m)) *
        (∏ m : Fin n, U_cart_to_szᴴ (ρ m) (τ m)) =
      ((U_cart_to_sz * A) (σ j) (ρ j) * U_cart_to_szᴴ (ρ j) (τ j)) *
        ∏ m ∈ Finset.univ.erase j, (U_cart_to_sz (σ m) (ρ m) * U_cart_to_szᴴ (ρ m) (τ m)) := fun ρ => by
    rw [← Finset.mul_prod_erase Finset.univ (fun m => U_cart_to_szᴴ (ρ m) (τ m)) (Finset.mem_univ j),
      Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun ρ _ => h1 ρ]
  let e : Spin1Cfg n ≃ Fin 3 × ({m : Fin n // m ≠ j} → Fin 3) :=
    { toFun := fun ρ => (ρ j, fun m => ρ m.1)
      invFun := fun p m => if h : m = j then p.1 else p.2 ⟨m, h⟩
      left_inv := fun ρ => funext fun m => by dsimp only; split_ifs with h; exact h ▸ rfl; rfl
      right_inv := fun ⟨x, f⟩ => Prod.ext (by simp) (funext fun m => by simp [m.2]) }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hrew : ∀ (x : Fin 3) (f : {m : Fin n // m ≠ j} → Fin 3),
      ((U_cart_to_sz * A) (σ j) (e.symm (x, f) j) * U_cart_to_szᴴ (e.symm (x, f) j) (τ j)) *
        ∏ m ∈ Finset.univ.erase j,
          (U_cart_to_sz (σ m) (e.symm (x, f) m) * U_cart_to_szᴴ (e.symm (x, f) m) (τ m)) =
      ((U_cart_to_sz * A) (σ j) x * U_cart_to_szᴴ x (τ j)) *
        ∏ m : {m : Fin n // m ≠ j}, (U_cart_to_sz (σ m.1) (f m) * U_cart_to_szᴴ (f m) (τ m.1)) := fun x f => by
    congr 1
    · simp [e]
    · refine Finset.prod_bij (fun m hm => (⟨m, (Finset.mem_erase.mp hm).1⟩ : {m : Fin n // m ≠ j}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun m _ => ⟨m.1, Finset.mem_erase.mpr ⟨m.2, Finset.mem_univ _⟩, rfl⟩)
        (fun m hm => by simp [e, (Finset.mem_erase.mp hm).1])
  simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul]
  have hps : (∑ i : {m : Fin n // m ≠ j} → Fin 3,
      ∏ m : {m : Fin n // m ≠ j}, (U_cart_to_sz (σ m.1) (i m) * U_cart_to_szᴴ (i m) (τ m.1))) =
      ∏ m : {m : Fin n // m ≠ j}, ∑ x : Fin 3, (U_cart_to_sz (σ m.1) x * U_cart_to_szᴴ x (τ m.1)) :=
    (Fintype.prod_sum (fun (m : {m : Fin n // m ≠ j}) (x : Fin 3) =>
      U_cart_to_sz (σ m.1) x * U_cart_to_szᴴ x (τ m.1))).symm
  rw [hps]
  have horth : ∀ m : {m : Fin n // m ≠ j},
      (∑ x : Fin 3, U_cart_to_sz (σ m.1) x * U_cart_to_szᴴ x (τ m.1)) = if σ m.1 = τ m.1 then 1 else 0 := fun m => by
    have h := congrFun (congrFun U_cart_to_sz_unitary.1 (σ m.1)) (τ m.1)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [horth]
  by_cases hall : ∀ m : Fin n, m ≠ j → σ m = τ m
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hall))]
    have hprod1 : (∏ m : {m : Fin n // m ≠ j}, (if σ m.1 = τ m.1 then (1 : ℂ) else 0)) = 1 :=
      Finset.prod_eq_one fun m _ => ite_eq_left_iff.mpr (fun h => False.elim (h (hall m.1 m.2)))
    rw [hprod1, mul_one]; rfl
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hall h))]
    push Not at hall
    rcases hall with ⟨m₀, hm₀, hne⟩
    have hprod0 : (∏ m : {m : Fin n // m ≠ j}, (if σ m.1 = τ m.1 then (1 : ℂ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨m₀, hm₀⟩)
        (ite_eq_right_iff.mpr (fun h => False.elim (hne h)))
    rw [hprod0, mul_zero]

lemma S_weight_0_eq :
    S_weight 0 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (Sp_sz.map Complex.ofReal + Sm_sz.map Complex.ofReal) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [S_weight, Sp_sz, Sm_sz, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply]

lemma S_weight_1_eq :
    S_weight 1 = (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) •
      (Sp_sz.map Complex.ofReal - Sm_sz.map Complex.ofReal) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [S_weight, Sp_sz, Sm_sz, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply]

lemma S_weight_2_eq : S_weight 2 = Sz_sz.map Complex.ofReal := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [S_weight, Sz_sz, Matrix.map_apply]

lemma S_weight_2_sq_eq : S_weight 2 * S_weight 2 = SzSq_sz.map Complex.ofReal := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [S_weight, SzSq_sz, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three]

/-- Exact unitary equivalence between concrete Cartesian `H_spin1 n hn D rotI` and `H_sz n hn D`. -/
theorem U_ring_conj_H_spin1 (n : ℕ) (hn : 3 ≤ n) (D : ℝ) :
    U_ring n * (H_spin1 n hn D rotI).map Complex.ofReal * (U_ring n)ᴴ =
      (H_sz n hn D).map Complex.ofReal := by
  have hU := (U_ring_unitary n).2
  have hmap_add : ∀ A B : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ,
      (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := fun A B => by
    ext σ τ; simp
  have hmap_mul : ∀ A B : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ,
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := fun A B => by
    ext σ τ; simp [Matrix.mul_apply]
  have hmap_smul : ∀ (c : ℝ) (A : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ),
      (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := fun c A => by
    ext σ τ; simp
  have hmap_neg : ∀ A : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ,
      (-A).map Complex.ofReal = -(A.map Complex.ofReal) := fun A => by
    ext σ τ; simp
  have hmap_sum : ∀ (f : Fin n → Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ),
      (∑ j : Fin n, f j).map Complex.ofReal = ∑ j : Fin n, (f j).map Complex.ofReal := fun f => by
    ext σ τ; simp [Matrix.sum_apply]
  have hmap_sum3 : ∀ (f : Fin 3 → Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ),
      (∑ j : Fin 3, f j).map Complex.ofReal = ∑ j : Fin 3, (f j).map Complex.ofReal := fun f => by
    ext σ τ; simp [Matrix.sum_apply]
  have hsc_add : ∀ (j : Fin n) (A B : Matrix (Fin 3) (Fin 3) ℂ),
      singleSiteC n j (A + B) = singleSiteC n j A + singleSiteC n j B := fun j A B => by
    ext σ τ; simp only [singleSiteC, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> ring
  have hsc_sub : ∀ (j : Fin n) (A B : Matrix (Fin 3) (Fin 3) ℂ),
      singleSiteC n j (A - B) = singleSiteC n j A - singleSiteC n j B := fun j A B => by
    ext σ τ; simp only [singleSiteC, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> ring
  have hsc_smul : ∀ (j : Fin n) (c : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ),
      singleSiteC n j (c • A) = c • singleSiteC n j A := fun j c A => by
    ext σ τ; simp only [singleSiteC, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring
  unfold H_spin1 H_bonds H_aniso H_sz
  rw [hmap_add, hmap_add, hmap_smul, hmap_smul, hmap_sum, hmap_sum, hmap_sum, hmap_sum,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hrot : (if j.val + 1 = n then rotI else rotI) = rotI := by simp
    rw [hrot]
    unfold bondOp
    simp only [rotI, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    rw [hmap_neg, hmap_sum3, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul,
      hmap_add, hmap_add, hmap_mul, hmap_mul, hmap_mul]
    have hterm : ∀ α : Fin 3,
        -(U_ring n * ((singleSite n j (G_mat α) * singleSite n (nextSite hn j) (G_mat α)).map Complex.ofReal) * (U_ring n)ᴴ) =
          singleSiteC n j (S_weight α) * singleSiteC n (nextSite hn j) (S_weight α) := fun α => by
      rw [hmap_mul, singleSite_map_ofReal, singleSite_map_ofReal]
      have hI : -(singleSiteC n j ((G_mat α).map Complex.ofReal) *
            singleSiteC n (nextSite hn j) ((G_mat α).map Complex.ofReal)) =
          singleSiteC n j ((-Complex.I) • (G_mat α).map Complex.ofReal) *
            singleSiteC n (nextSite hn j) ((-Complex.I) • (G_mat α).map Complex.ofReal) := by
        rw [hsc_smul, hsc_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hi2 : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by simp [Complex.I_sq]
        rw [hi2, neg_one_smul]
      calc -(U_ring n * (singleSiteC n j ((G_mat α).map Complex.ofReal) *
              singleSiteC n (nextSite hn j) ((G_mat α).map Complex.ofReal)) * (U_ring n)ᴴ)
          = U_ring n * (-(singleSiteC n j ((G_mat α).map Complex.ofReal) *
              singleSiteC n (nextSite hn j) ((G_mat α).map Complex.ofReal))) * (U_ring n)ᴴ := by
            rw [Matrix.mul_neg, Matrix.neg_mul]
        _ = U_ring n * (singleSiteC n j ((-Complex.I) • (G_mat α).map Complex.ofReal) *
              singleSiteC n (nextSite hn j) ((-Complex.I) • (G_mat α).map Complex.ofReal)) * (U_ring n)ᴴ := by
            rw [hI]
        _ = (U_ring n * singleSiteC n j ((-Complex.I) • (G_mat α).map Complex.ofReal) * (U_ring n)ᴴ) *
              (U_ring n * singleSiteC n (nextSite hn j) ((-Complex.I) • (G_mat α).map Complex.ofReal) * (U_ring n)ᴴ) := by
            simp only [Matrix.mul_assoc]
            have hmid : (U_ring n)ᴴ * (U_ring n *
                (singleSiteC n (nextSite hn j) ((-Complex.I) • (G_mat α).map Complex.ofReal) * (U_ring n)ᴴ)) =
                singleSiteC n (nextSite hn j) ((-Complex.I) • (G_mat α).map Complex.ofReal) * (U_ring n)ᴴ := by
              rw [← Matrix.mul_assoc (U_ring n)ᴴ (U_ring n), hU, Matrix.one_mul]
            rw [hmid]
        _ = singleSiteC n j (S_weight α) * singleSiteC n (nextSite hn j) (S_weight α) := by
            rw [U_ring_singleSiteC_conj, U_ring_singleSiteC_conj, U_cart_to_sz_conj_S]
    rw [← Finset.sum_neg_distrib]
    simp_rw [hterm, Fin.sum_univ_three]
    rw [S_weight_0_eq, S_weight_1_eq, S_weight_2_eq,
      singleSite_map_ofReal, singleSite_map_ofReal, singleSite_map_ofReal,
      singleSite_map_ofReal, singleSite_map_ofReal, singleSite_map_ofReal]
    set Pj := singleSiteC n j (Sp_sz.map Complex.ofReal)
    set Mj := singleSiteC n j (Sm_sz.map Complex.ofReal)
    set Pk := singleSiteC n (nextSite hn j) (Sp_sz.map Complex.ofReal)
    set Mk := singleSiteC n (nextSite hn j) (Sm_sz.map Complex.ofReal)
    set Zj := singleSiteC n j (Sz_sz.map Complex.ofReal)
    set Zk := singleSiteC n (nextSite hn j) (Sz_sz.map Complex.ofReal)
    rw [hsc_smul, hsc_add, hsc_smul, hsc_add, hsc_smul, hsc_sub, hsc_smul, hsc_sub]
    have hr2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num)
      push_cast; linear_combination hsq / 4
    have hri2 : (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) * (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) = -(1 / 2 : ℂ) := by
      calc (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) * (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ))
          = (Complex.I * Complex.I) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) := by ring
        _ = (-1 : ℂ) * (1 / 2 : ℂ) := by rw [Complex.I_mul_I, hr2]
        _ = -(1 / 2 : ℂ) := by ring
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr2, hri2]
    ext σ τ
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_add, add_mul, mul_sub, sub_mul]
    ring
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [singleSite_map_ofReal, singleSite_map_ofReal, U_ring_singleSiteC_conj,
      U_cart_to_sz_conj_SzSq, S_weight_2_sq_eq]

/-- **Real Cartesian Variational Witness Lift from `S^z` Weight Basis**:
from any real `S^z`-basis vector `φ` with `0 < ⟨φ, φ⟩` and shifted Rayleigh energy `≤ 0`,
extracts a real Cartesian vector `ψ : Spin1Cfg n → ℝ` satisfying the exact variational hypothesis
of `H_spin1 n hn D rotI`! -/
theorem exists_real_cart_rayleigh_of_sz {n : ℕ} (hn : 3 ≤ n) (D a : ℝ)
    (φ : Spin1Cfg n → ℝ) (hφ_nz : 0 < dotProduct φ φ)
    (hφ_le : dotProduct φ ((H_sz n hn D).mulVec φ) + (a * (n : ℝ)) * dotProduct φ φ ≤ 0) :
    ∃ ψ : Spin1Cfg n → ℝ, 0 < dotProduct ψ ψ ∧
      dotProduct ψ ((H_spin1 n hn D rotI).mulVec ψ) + (a * (n : ℝ)) * dotProduct ψ ψ ≤ 0 := by
  let Hs : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ := H_spin1 n hn D rotI + (a * (n : ℝ)) • 1
  have hHs_symm : Hsᵀ = Hs := by
    have hH := H_spin1_isHermitian n hn D rotI
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
    simp [Hs, hH]
  let φC : Spin1Cfg n → ℂ := fun σ => (φ σ : ℂ)
  let ψC : Spin1Cfg n → ℂ := (U_ring n)ᴴ.mulVec φC
  let ψRe : Spin1Cfg n → ℝ := fun σ => (ψC σ).re
  let ψIm : Spin1Cfg n → ℝ := fun σ => (ψC σ).im
  have hU_r := (U_ring_unitary n).1
  have hU_l := (U_ring_unitary n).2
  have hstar_eq : star ψC = (star φC) ᵥ* U_ring n := by
    ext σ
    simp only [ψC, Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, mul_comm]
  -- Norm conservation: dot ψRe ψRe + dot ψIm ψIm = dot φ φ
  have hnorm : dotProduct ψRe ψRe + dotProduct ψIm ψIm = dotProduct φ φ := by
    have hc : dotProduct (star ψC) ψC = ((dotProduct φ φ : ℝ) : ℂ) := by
      rw [hstar_eq]
      dsimp only [ψC]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU_r, Matrix.vecMul_one]
      simp only [φC, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_sum, Complex.ofReal_mul]
    have hre := congrArg Complex.re hc
    simp only [Complex.ofReal_re] at hre
    rw [← hre]
    simp only [dotProduct, ψRe, ψIm, Pi.star_apply, Complex.star_def, Complex.re_sum,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add,
      Finset.sum_add_distrib]
  -- Energy conservation: ⟨ψRe, Hs ψRe⟩ + ⟨ψIm, Hs ψIm⟩ = ⟨φ, (H_sz + a*n*I) φ⟩
  have henergy : dotProduct ψRe (Hs.mulVec ψRe) + dotProduct ψIm (Hs.mulVec ψIm) =
      dotProduct φ ((H_sz n hn D).mulVec φ) + (a * (n : ℝ)) * dotProduct φ φ := by
    have hconj_s : U_ring n * Hs.map Complex.ofReal * (U_ring n)ᴴ =
        (H_sz n hn D + (a * (n : ℝ)) • 1).map Complex.ofReal := by
      have hmap_add : ∀ A B : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ,
          (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := fun A B => by
        ext σ τ; simp
      have hmap_smul : ∀ (c : ℝ) (A : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ),
          (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := fun c A => by
        ext σ τ; simp
      have hmap_one : (1 : Matrix (Spin1Cfg n) (Spin1Cfg n) ℝ).map Complex.ofReal = 1 := by
        ext σ τ; simp [Matrix.one_apply]; split_ifs <;> simp
      dsimp only [Hs]
      rw [hmap_add, hmap_add, hmap_smul, hmap_one, Matrix.mul_add, Matrix.add_mul,
        U_ring_conj_H_spin1 n hn D, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_r]
    have hc : dotProduct (star ψC) ((Hs.map Complex.ofReal).mulVec ψC) =
        ((dotProduct φ ((H_sz n hn D).mulVec φ) + (a * (n : ℝ)) * dotProduct φ φ : ℝ) : ℂ) := by
      have hstep1 : dotProduct (star ψC) ((Hs.map Complex.ofReal).mulVec ψC) =
          dotProduct (star φC) ((U_ring n * Hs.map Complex.ofReal * (U_ring n)ᴴ).mulVec φC) := by
        rw [hstar_eq]
        dsimp only [ψC]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
      rw [hstep1, hconj_s]
      simp only [φC, dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Pi.star_apply, Complex.star_def,
        Complex.conj_ofReal, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_natCast]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      have hcast_ite : ∀ τ : Spin1Cfg n, ((if σ = τ then (1 : ℝ) else 0 : ℝ) : ℂ) = if σ = τ then 1 else 0 := fun τ => by
        split_ifs <;> simp
      simp_rw [hcast_ite]
      have hdiag : ∑ τ : Spin1Cfg n, (φ σ : ℂ) * ((a : ℂ) * (n : ℂ) * (if σ = τ then (1 : ℂ) else 0) * (φ τ : ℂ)) =
          (a : ℂ) * (n : ℂ) * ((φ σ : ℂ) * (φ σ : ℂ)) := by
        rw [Finset.sum_eq_single σ]
        · simp; ring
        · intro τ _ hτσ; rw [ite_eq_right_iff.mpr (fun h => False.elim (hτσ h.symm))]; ring
        · intro h; exact absurd (Finset.mem_univ σ) h
      calc ∑ τ : Spin1Cfg n, (φ σ : ℂ) * (((H_sz n hn D σ τ : ℂ) +
              (a : ℂ) * (n : ℂ) * (if σ = τ then (1 : ℂ) else 0)) * (φ τ : ℂ))
          = (∑ τ : Spin1Cfg n, (φ σ : ℂ) * ((H_sz n hn D σ τ : ℂ) * (φ τ : ℂ))) +
            (∑ τ : Spin1Cfg n, (φ σ : ℂ) * ((a : ℂ) * (n : ℂ) * (if σ = τ then (1 : ℂ) else 0) * (φ τ : ℂ))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun τ _ => by ring
        _ = (∑ τ : Spin1Cfg n, (φ σ : ℂ) * ((H_sz n hn D σ τ : ℂ) * (φ τ : ℂ))) +
            (a : ℂ) * (n : ℂ) * ((φ σ : ℂ) * (φ σ : ℂ)) := by rw [hdiag]
    have hre := congrArg Complex.re hc
    simp only [Complex.ofReal_re] at hre
    rw [← hre]
    have hexp : (dotProduct (star ψC) ((Hs.map Complex.ofReal).mulVec ψC)).re =
        ∑ σ : Spin1Cfg n, ∑ τ : Spin1Cfg n,
          Hs σ τ * (ψRe σ * ψRe τ + ψIm σ * ψIm τ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
        Complex.re_sum, Finset.mul_sum, ψRe, ψIm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [hexp]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine Finset.sum_congr rfl fun τ _ => by ring
  have hRe_nn : 0 ≤ dotProduct ψRe ψRe := Finset.sum_nonneg fun σ _ => mul_self_nonneg (ψRe σ)
  have hIm_nn : 0 ≤ dotProduct ψIm ψIm := Finset.sum_nonneg fun σ _ => mul_self_nonneg (ψIm σ)
  have hHs_eq : ∀ v : Spin1Cfg n → ℝ,
      dotProduct v (Hs.mulVec v) =
        dotProduct v ((H_spin1 n hn D rotI).mulVec v) + (a * (n : ℝ)) * dotProduct v v := fun v => by
    simp only [Hs, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  by_cases h1 : 0 < dotProduct ψRe ψRe ∧ dotProduct ψRe (Hs.mulVec ψRe) ≤ 0
  · exact ⟨ψRe, h1.1, by rw [← hHs_eq ψRe]; exact h1.2⟩
  · refine ⟨ψIm, ?_, ?_⟩
    · by_cases hRe0 : dotProduct ψRe ψRe = 0
      · linarith
      · have hRe_pos : 0 < dotProduct ψRe ψRe := lt_of_le_of_ne hRe_nn (Ne.symm hRe0)
        have hE_Re_pos : 0 < dotProduct ψRe (Hs.mulVec ψRe) := by
          by_contra hle; push Not at hle; exact h1 ⟨hRe_pos, hle⟩
        have hE_Im_neg : dotProduct ψIm (Hs.mulVec ψIm) < 0 := by linarith
        by_contra hIm_le
        have hIm0 : dotProduct ψIm ψIm = 0 := le_antisymm (not_lt.mp hIm_le) hIm_nn
        have hψIm_zero : ψIm = 0 := by
          funext σ
          have hsq : ψIm σ * ψIm σ = 0 := by
            have := Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => mul_self_nonneg (ψIm τ)) |>.mp hIm0 σ (Finset.mem_univ σ)
            exact this
          exact mul_self_eq_zero.mp hsq
        rw [hψIm_zero, Matrix.mulVec_zero, dotProduct_zero] at hE_Im_neg
        linarith
    · rw [← hHs_eq ψIm]
      by_cases hRe0 : dotProduct ψRe ψRe = 0
      · have hψRe_zero : ψRe = 0 := by
          funext σ
          have hsq := Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => mul_self_nonneg (ψRe τ)) |>.mp hRe0 σ (Finset.mem_univ σ)
          exact mul_self_eq_zero.mp hsq
        rw [hψRe_zero, Matrix.mulVec_zero, dotProduct_zero, zero_add] at henergy
        linarith
      · have hRe_pos : 0 < dotProduct ψRe ψRe := lt_of_le_of_ne hRe_nn (Ne.symm hRe0)
        have hE_Re_pos : 0 < dotProduct ψRe (Hs.mulVec ψRe) := by
          by_contra hle; push Not at hle; exact h1 ⟨hRe_pos, hle⟩
        linarith

/-! ## Section 2: General Bond-Dimension `χ` Periodic Spin-1 MPS Contraction -/

/-- Distributing a finite sum over `Spin1Cfg n = Fin n → Fin 3` through `matProd`. -/
lemma sum_matProd_fin3 {γ : Type*} [Fintype γ] [DecidableEq γ] :
    ∀ {n : ℕ} (T : Fin n → Fin 3 → Matrix γ γ ℝ),
      ∑ σ : Spin1Cfg n, matProd (fun k => T k (σ k)) =
        matProd (fun k => ∑ s : Fin 3, T k s)
  | 0, _ => by simp [matProd]
  | n + 1, T => by
    let e : Spin1Cfg (n + 1) ≃ Fin 3 × Spin1Cfg n :=
      { toFun := fun σ => (σ 0, fun k => σ k.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun σ => by funext k; refine Fin.cases ?_ ?_ k <;> simp
        right_inv := fun ⟨s0, sr⟩ => by ext <;> simp }
    rw [← Equiv.sum_comp e.symm]
    simp only [e, Equiv.coe_fn_symm_mk, matProd, Fin.cons_zero, Fin.cons_succ]
    rw [Fintype.sum_prod_type]
    simp_rw [← Matrix.mul_sum, sum_matProd_fin3]
    rw [← Matrix.sum_mul]

/-- Trace of an adjacent pair `(X, Y)` at `(j, nextSite hn j)` inside `M^(n-2)` (`3 ≤ n`). -/
lemma trace_matProd_adj_pair {γ : Type*} [Fintype γ] [DecidableEq γ]
    {n : ℕ} (hn3 : 3 ≤ n) (M X Y : Matrix γ γ ℝ) (j : Fin n) :
    Matrix.trace (matProd (fun k : Fin n =>
        if k = j then X else if k = nextSite hn3 j then Y else M)) =
      Matrix.trace (X * Y * M ^ (n - 2)) := by
  have hjne := ne_nextSite hn3 j
  by_cases hlast : j.val + 1 < n
  · have hmod : (nextSite hn3 j).val = j.val + 1 := Nat.mod_eq_of_lt hlast
    have hn : j.val + (2 + (n - 2 - j.val)) = n := by omega
    let e : Fin (j.val + (2 + (n - 2 - j.val))) ≃ Fin n := finCongr hn
    rw [matProd_cast hn (fun k : Fin n => if k = j then X else if k = nextSite hn3 j then Y else M),
      matProd_append, matProd_append]
    have hL : matProd (fun i : Fin j.val =>
        if e (Fin.castAdd _ i) = j then X else if e (Fin.castAdd _ i) = nextSite hn3 j then Y else M) = M ^ j.val := by
      rw [← matProd_const]; refine matProd_congr fun i => ?_
      have h1 : e (Fin.castAdd _ i) ≠ j := fun h => by have := congrArg Fin.val h; simp [e] at this; omega
      have h2 : e (Fin.castAdd _ i) ≠ nextSite hn3 j := fun h => by
        have := congrArg Fin.val h; simp [e, hmod] at this; omega
      simp [h1, h2]
    have hMid : matProd (fun i : Fin 2 =>
        if e (Fin.natAdd j.val (Fin.castAdd _ i)) = j then X
        else if e (Fin.natAdd j.val (Fin.castAdd _ i)) = nextSite hn3 j then Y else M) = X * Y := by
      simp only [matProd, mul_one]
      have h0 : e (Fin.natAdd j.val (Fin.castAdd _ (0 : Fin 2))) = j := by ext; simp [e]
      have h1b : e (Fin.natAdd j.val (Fin.castAdd _ (1 : Fin 2))) = nextSite hn3 j := by
        ext; simp [e, hmod]
      simp [h0, h1b, hjne.symm]
    have hR : matProd (fun i : Fin (n - 2 - j.val) =>
        if e (Fin.natAdd j.val (Fin.natAdd 2 i)) = j then X
        else if e (Fin.natAdd j.val (Fin.natAdd 2 i)) = nextSite hn3 j then Y else M) = M ^ (n - 2 - j.val) := by
      rw [← matProd_const]; refine matProd_congr fun i => ?_
      have h1 : e (Fin.natAdd j.val (Fin.natAdd 2 i)) ≠ j := fun h => by
        have := congrArg Fin.val h; simp [e] at this
      have h2 : e (Fin.natAdd j.val (Fin.natAdd 2 i)) ≠ nextSite hn3 j := fun h => by
        have := congrArg Fin.val h; simp [e, hmod] at this; omega
      simp [h1, h2]
    change Matrix.trace (matProd (fun i : Fin j.val =>
        if e (Fin.castAdd _ i) = j then X else if e (Fin.castAdd _ i) = nextSite hn3 j then Y else M) *
      (matProd (fun i : Fin 2 =>
        if e (Fin.natAdd j.val (Fin.castAdd _ i)) = j then X
        else if e (Fin.natAdd j.val (Fin.castAdd _ i)) = nextSite hn3 j then Y else M) *
       matProd (fun i : Fin (n - 2 - j.val) =>
        if e (Fin.natAdd j.val (Fin.natAdd 2 i)) = j then X
        else if e (Fin.natAdd j.val (Fin.natAdd 2 i)) = nextSite hn3 j then Y else M))) = _
    rw [hL, hMid, hR, Matrix.trace_mul_comm (M ^ j.val), Matrix.mul_assoc, ← pow_add]
    rw [show n - 2 - j.val + j.val = n - 2 by omega]
  · -- Wrap-around bond: j = n - 1, nextSite j = 0!
    have hj_last : j.val = n - 1 := by omega
    have hnext0 : (nextSite hn3 j).val = 0 := by
      simp [nextSite, show j.val + 1 = n by omega]
    have hn : 1 + ((n - 2) + 1) = n := by omega
    let e : Fin (1 + ((n - 2) + 1)) ≃ Fin n := finCongr hn
    rw [matProd_cast hn (fun k : Fin n => if k = j then X else if k = nextSite hn3 j then Y else M),
      matProd_append, matProd_append]
    have hL : matProd (fun i : Fin 1 =>
        if e (Fin.castAdd _ i) = j then X else if e (Fin.castAdd _ i) = nextSite hn3 j then Y else M) = Y := by
      simp only [matProd, mul_one]
      have h2 : e (Fin.castAdd _ (0 : Fin 1)) = nextSite hn3 j := by
        ext; simp [e, hnext0]
      simp [h2, hjne.symm]
    have hMid : matProd (fun i : Fin (n - 2) =>
        if e (Fin.natAdd 1 (Fin.castAdd 1 i)) = j then X
        else if e (Fin.natAdd 1 (Fin.castAdd 1 i)) = nextSite hn3 j then Y else M) = M ^ (n - 2) := by
      rw [← matProd_const]; refine matProd_congr fun i => ?_
      have h1 : e (Fin.natAdd 1 (Fin.castAdd 1 i)) ≠ j := fun h => by
        have := congrArg Fin.val h; simp [e, hj_last] at this; omega
      have h2 : e (Fin.natAdd 1 (Fin.castAdd 1 i)) ≠ nextSite hn3 j := fun h => by
        have := congrArg Fin.val h; simp [e, hnext0] at this
      simp [h1, h2]
    have hR : matProd (fun i : Fin 1 =>
        if e (Fin.natAdd 1 (Fin.natAdd (n - 2) i)) = j then X
        else if e (Fin.natAdd 1 (Fin.natAdd (n - 2) i)) = nextSite hn3 j then Y else M) = X := by
      simp only [matProd, mul_one]
      have h1 : e (Fin.natAdd 1 (Fin.natAdd (n - 2) (0 : Fin 1))) = j := by
        ext; simp [e, hj_last]; omega
      simp [h1]
    change Matrix.trace (matProd (fun i : Fin 1 =>
        if e (Fin.castAdd _ i) = j then X else if e (Fin.castAdd _ i) = nextSite hn3 j then Y else M) *
      (matProd (fun i : Fin (n - 2) =>
        if e (Fin.natAdd 1 (Fin.castAdd 1 i)) = j then X
        else if e (Fin.natAdd 1 (Fin.castAdd 1 i)) = nextSite hn3 j then Y else M) *
       matProd (fun i : Fin 1 =>
        if e (Fin.natAdd 1 (Fin.natAdd (n - 2) i)) = j then X
        else if e (Fin.natAdd 1 (Fin.natAdd (n - 2) i)) = nextSite hn3 j then Y else M))) = _
    rw [hL, hMid, hR, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ X, ← Matrix.mul_assoc]

/-- Periodic spin-1 MPS state `φ_L(σ) = Tr(∏_{k=0}^{L-1} A_{σ_k})` of bond dimension `χ`. -/
def mpsVec {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) (L : ℕ) : Spin1Cfg L → ℝ :=
  fun σ => Matrix.trace (matProd (fun k => A (σ k)))

/-- Single-site operator transfer matrix `E_op A M = ∑_{s,t} M_{s,t} (A_s ⊗ A_t)`. -/
def E_op {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ :=
  ∑ s : Fin 3, ∑ t : Fin 3, (M s t) • ((A s) ⊗ₖ (A t))

/-- MPS norm transfer matrix `T_mps A = ∑_s A_s ⊗ A_s`. -/
def T_mps {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) :
    Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ :=
  ∑ s : Fin 3, (A s) ⊗ₖ (A s)

lemma E_op_one {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) : E_op A 1 = T_mps A := by
  simp [E_op, T_mps, Matrix.one_apply]

/-- Spin-1 local transfer matrices `E_Sz`, `E_Sp`, `E_Sm`, `E_SzSq`. -/
def E_Sz {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) := E_op A Sz_sz
def E_Sp {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) := E_op A Sp_sz
def E_Sm {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) := E_op A Sm_sz
def E_SzSq {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) := E_op A SzSq_sz

/-- Two-site Heisenberg bond transfer operator `O_Heis A`. -/
def O_Heis {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) :
    Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ :=
  E_Sz A * E_Sz A + E_Sp A * E_Sm A + E_Sm A * E_Sp A

/-- Shifted energy-density transfer operator `B_shifted A D a = O_Heis + D (E_SzSq * T) + a T^2`. -/
def B_shifted {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) (D a : ℝ) :
    Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ :=
  O_Heis A + D • (E_SzSq A * T_mps A) + a • (T_mps A * T_mps A)

/-- Master bilinear contraction identity for any `L`-site product of single-site operators `M_k`. -/
lemma spin1_mps_product_expect {χ L : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ)
    (M : Fin L → Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ σ : Spin1Cfg L, ∑ τ : Spin1Cfg L,
        mpsVec A L σ * (∏ k : Fin L, M k (σ k) (τ k)) * mpsVec A L τ =
      Matrix.trace (matProd (fun k => E_op A (M k))) := by
  have hterm : ∀ (σ τ : Spin1Cfg L),
      mpsVec A L σ * (∏ k : Fin L, M k (σ k) (τ k)) * mpsVec A L τ =
        Matrix.trace (matProd (fun k => (M k (σ k) (τ k)) • ((A (σ k)) ⊗ₖ (A (τ k))))) := fun σ τ => by
    rw [matProd_smul, Matrix.trace_smul, smul_eq_mul, ← matProd_kronecker, Matrix.trace_kronecker]
    dsimp only [mpsVec]; ring
  simp_rw [hterm, ← Matrix.trace_sum]
  congr 1
  -- Combine double sum over `(σ, τ)` into sum over `Fin L → Fin 3 × Fin 3`
  let e : (Spin1Cfg L × Spin1Cfg L) ≃ (Fin L → Fin 3 × Fin 3) :=
    { toFun := fun p k => (p.1 k, p.2 k)
      invFun := fun f => (fun k => (f k).1, fun k => (f k).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hprod_sum : ∀ {n : ℕ} (F : Fin n → Fin 3 → Fin 3 → Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ),
      ∑ σ : Spin1Cfg n, ∑ τ : Spin1Cfg n, matProd (fun k => F k (σ k) (τ k)) =
        matProd (fun k => ∑ s : Fin 3, ∑ t : Fin 3, F k s t) := by
    intro n
    induction n with
    | zero => intro F; simp [matProd]
    | succ n ih =>
      intro F
      let e1 : Spin1Cfg (n + 1) ≃ Fin 3 × Spin1Cfg n :=
        { toFun := fun σ => (σ 0, fun k => σ k.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun σ => by funext k; refine Fin.cases ?_ ?_ k <;> simp
          right_inv := fun ⟨_, _⟩ => by ext <;> simp }
      rw [← Equiv.sum_comp e1.symm]
      simp_rw [← Equiv.sum_comp e1.symm]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, e1, Equiv.coe_fn_symm_mk, matProd, Fin.cons_zero, Fin.cons_succ]
      have hcomm : ∀ s0 : Fin 3,
          (∑ sr : Spin1Cfg n, ∑ t0 : Fin 3, ∑ tr : Spin1Cfg n,
            F 0 s0 t0 * matProd (fun k => F k.succ (sr k) (tr k))) =
          ∑ t0 : Fin 3, F 0 s0 t0 * ∑ sr : Spin1Cfg n, ∑ tr : Spin1Cfg n,
            matProd (fun k => F k.succ (sr k) (tr k)) := fun s0 => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t0 _ => ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun sr _ => ?_
        rw [Matrix.mul_sum]
      simp_rw [hcomm, ih (fun k s t => F k.succ s t), ← Matrix.sum_mul]
  exact hprod_sum (fun k s t => (M k s t) • ((A s) ⊗ₖ (A t)))

/-- **Periodic Spin-1 MPS Norm Identity (`∀ L`)**: `⟨φ_L, φ_L⟩ = Tr((T_mps A)^L)`. -/
theorem spin1_mps_norm_eq_trace {χ L : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) :
    dotProduct (mpsVec A L) (mpsVec A L) = Matrix.trace ((T_mps A) ^ L) := by
  have h := spin1_mps_product_expect A (fun _ : Fin L => (1 : Matrix (Fin 3) (Fin 3) ℝ))
  simp_rw [E_op_one, matProd_const] at h
  rw [← h]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single σ]
  · simp [Matrix.one_apply]
  · intro τ _ hτσ
    have hex : ∃ k : Fin L, σ k ≠ τ k := by
      by_contra hall; push Not at hall; exact hτσ (funext hall).symm
    rcases hex with ⟨k, hk⟩
    have hp0 : (∏ m : Fin L, (1 : Matrix (Fin 3) (Fin 3) ℝ) (σ m) (τ m)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Matrix.one_apply, hk])
    rw [hp0]; ring
  · intro hm; exact absurd (Finset.mem_univ σ) hm

/-- Single-site expectation `⟨φ_L, singleSite(j, P) φ_L⟩ = Tr(E_op A P * T_mps^{L-1})` (`1 ≤ L`). -/
lemma spin1_mps_singleSite_expect {χ L : ℕ} (hL : 1 ≤ L)
    (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) (j : Fin L) (P : Matrix (Fin 3) (Fin 3) ℝ) :
    dotProduct (mpsVec A L) ((singleSite L j P).mulVec (mpsVec A L)) =
      Matrix.trace (E_op A P * (T_mps A) ^ (L - 1)) := by
  have h := spin1_mps_product_expect A (fun k : Fin L => if k = j then P else 1)
  have hL_eq : dotProduct (mpsVec A L) ((singleSite L j P).mulVec (mpsVec A L)) =
      ∑ σ : Spin1Cfg L, ∑ τ : Spin1Cfg L,
        mpsVec A L σ * (∏ k : Fin L, (if k = j then P else (1 : Matrix (Fin 3) (Fin 3) ℝ)) (σ k) (τ k)) *
        mpsVec A L τ := by
    simp only [dotProduct, Matrix.mulVec, singleSite, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    have hprod : (∏ k : Fin L, (if k = j then P else (1 : Matrix (Fin 3) (Fin 3) ℝ)) (σ k) (τ k)) =
        if ∀ m : Fin L, m ≠ j → σ m = τ m then P (σ j) (τ j) else 0 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [ite_true]
      have hrest : (∏ k ∈ Finset.univ.erase j,
          (if k = j then P else (1 : Matrix (Fin 3) (Fin 3) ℝ)) (σ k) (τ k)) =
          if ∀ m : Fin L, m ≠ j → σ m = τ m then 1 else 0 := by
        by_cases hall : ∀ m : Fin L, m ≠ j → σ m = τ m
        · rw [ite_eq_left_iff.mpr fun h => False.elim (h hall)]
          refine Finset.prod_eq_one fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          simp [hkj, Matrix.one_apply, hall k hkj]
        · rw [ite_eq_right_iff.mpr fun h => False.elim (hall h)]
          push Not at hall; rcases hall with ⟨m₀, hm₀, hne⟩
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hm₀, Finset.mem_univ _⟩)
            (by simp [hm₀, Matrix.one_apply, hne])
      rw [hrest]; split_ifs <;> ring
    rw [hprod]; ring
  rw [hL_eq, h]
  have hfn : (fun k : Fin L => E_op A (if k = j then P else 1)) =
      fun k : Fin L => if k = j then E_op A P else T_mps A := funext fun k => by
    split_ifs <;> simp [E_op_one]
  rw [hfn, trace_matProd_single]

/-- Adjacent-bond expectation `⟨φ_L, singleSite(j, P) * singleSite(nextSite j, Q) φ_L⟩ = Tr(E_op P * E_op Q * T^{L-2})`. -/
lemma spin1_mps_adj_expect {χ L : ℕ} (hn3 : 3 ≤ L)
    (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) (j : Fin L) (P Q : Matrix (Fin 3) (Fin 3) ℝ) :
    dotProduct (mpsVec A L) ((singleSite L j P * singleSite L (nextSite hn3 j) Q).mulVec (mpsVec A L)) =
      Matrix.trace (E_op A P * E_op A Q * (T_mps A) ^ (L - 2)) := by
  have hjne := ne_nextSite hn3 j
  have h := spin1_mps_product_expect A (fun k : Fin L =>
    if k = j then P else if k = nextSite hn3 j then Q else 1)
  have hmat : ∀ σ τ : Spin1Cfg L,
      (singleSite L j P * singleSite L (nextSite hn3 j) Q) σ τ =
        ∏ k : Fin L, (if k = j then P else if k = nextSite hn3 j then Q else (1 : Matrix (Fin 3) (Fin 3) ℝ)) (σ k) (τ k) := by
    intro σ τ
    -- LHS exact evaluation via μ = Function.update σ j (τ j)
    have hmul : (singleSite L j P * singleSite L (nextSite hn3 j) Q) σ τ =
        if ∀ m : Fin L, m ≠ j → m ≠ nextSite hn3 j → σ m = τ m then
          P (σ j) (τ j) * Q (σ (nextSite hn3 j)) (τ (nextSite hn3 j))
        else 0 := by
      rw [Matrix.mul_apply]
      let μ : Spin1Cfg L := Function.update σ j (τ j)
      rw [Finset.sum_eq_single μ]
      · simp only [singleSite, Matrix.of_apply]
        have h1 : ∀ m : Fin L, m ≠ j → σ m = μ m := fun m hm => by simp [μ, Function.update_of_ne hm]
        have hμj : μ j = τ j := by simp [μ]
        have hμk : μ (nextSite hn3 j) = σ (nextSite hn3 j) := by simp [μ, Function.update_of_ne hjne.symm]
        have h2 : (∀ m : Fin L, m ≠ nextSite hn3 j → μ m = τ m) ↔
            (∀ m : Fin L, m ≠ j → m ≠ nextSite hn3 j → σ m = τ m) := by
          constructor
          · intro h m hmj hmk; rw [h1 m hmj]; exact h m hmk
          · intro h m hmk
            by_cases hmj : m = j
            · rw [hmj, hμj]
            · rw [← h1 m hmj]; exact h m hmj hmk
        simp only [h1, ite_true, h2, hμj, hμk]
        split_ifs <;> ring
      · intro ρ _ hρ
        simp only [singleSite, Matrix.of_apply]
        split_ifs with h1 h2
        · exfalso; apply hρ; funext m
          by_cases hmj : m = j
          · rw [hmj]; simp [μ, h2 j hjne]
          · simp [μ, Function.update_of_ne hmj, (h1 m hmj).symm]
        · simp
        · simp
        · simp
      · intro hm; exact absurd (Finset.mem_univ μ) hm
    rw [hmul]
    -- RHS product split off j and nextSite hn3 j
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hk_mem : nextSite hn3 j ∈ Finset.univ.erase j :=
      Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem]
    simp only [ite_true, hjne.symm, ite_false]
    have hrest : (∏ k ∈ (Finset.univ.erase j).erase (nextSite hn3 j),
        (if k = j then P else if k = nextSite hn3 j then Q else (1 : Matrix (Fin 3) (Fin 3) ℝ)) (σ k) (τ k)) =
        if ∀ m : Fin L, m ≠ j → m ≠ nextSite hn3 j → σ m = τ m then 1 else 0 := by
      by_cases hall : ∀ m : Fin L, m ≠ j → m ≠ nextSite hn3 j → σ m = τ m
      · rw [ite_eq_left_iff.mpr fun h => False.elim (h hall)]
        refine Finset.prod_eq_one fun k hk => ?_
        have hkk : k ≠ nextSite hn3 j := (Finset.mem_erase.mp hk).1
        have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hkj, hkk, Matrix.one_apply, hall k hkj hkk]
      · rw [ite_eq_right_iff.mpr fun h => False.elim (hall h)]
        push Not at hall; rcases hall with ⟨m₀, hm₀j, hm₀k, hne⟩
        exact Finset.prod_eq_zero
          (Finset.mem_erase.mpr ⟨hm₀k, Finset.mem_erase.mpr ⟨hm₀j, Finset.mem_univ _⟩⟩)
          (by simp [hm₀j, hm₀k, Matrix.one_apply, hne])
    rw [hrest]; split_ifs <;> ring
  have hL_eq : dotProduct (mpsVec A L) ((singleSite L j P * singleSite L (nextSite hn3 j) Q).mulVec (mpsVec A L)) =
      ∑ σ : Spin1Cfg L, ∑ τ : Spin1Cfg L,
        mpsVec A L σ * (∏ k : Fin L,
          (if k = j then P else if k = nextSite hn3 j then Q else (1 : Matrix (Fin 3) (Fin 3) ℝ)) (σ k) (τ k)) *
        mpsVec A L τ := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [hmat σ τ]; ring
  rw [hL_eq, h]
  have hfn : (fun k : Fin L => E_op A (if k = j then P else if k = nextSite hn3 j then Q else 1)) =
      fun k : Fin L => if k = j then E_op A P else if k = nextSite hn3 j then E_op A Q else T_mps A :=
    funext fun k => by split_ifs <;> simp [E_op_one]
  rw [hfn, trace_matProd_adj_pair hn3]

/-- **Periodic Spin-1 MPS Shifted Energy Identity (`∀ L ≥ 3, ∀ D, a ∈ ℝ`)**:
`⟨φ_L, H_sz(L, D) φ_L⟩ + (a * L) ⟨φ_L, φ_L⟩ = L * Tr(B_shifted A D a * (T_mps A)^(L-2))`. -/
theorem spin1_mps_energy_eq_trace {χ L : ℕ} (hn3 : 3 ≤ L)
    (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) (D a : ℝ) :
    dotProduct (mpsVec A L) ((H_sz L hn3 D).mulVec (mpsVec A L)) +
      (a * (L : ℝ)) * dotProduct (mpsVec A L) (mpsVec A L) =
      (L : ℝ) * Matrix.trace (B_shifted A D a * (T_mps A) ^ (L - 2)) := by
  unfold H_sz
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hsum_mv : ∀ (f : Fin L → Matrix (Spin1Cfg L) (Spin1Cfg L) ℝ) (v : Spin1Cfg L → ℝ),
      dotProduct v ((∑ j : Fin L, f j).mulVec v) = ∑ j : Fin L, dotProduct v ((f j).mulVec v) := by
    intro f v
    calc dotProduct v ((∑ j : Fin L, f j).mulVec v)
        = ∑ σ : Spin1Cfg L, ∑ τ : Spin1Cfg L, ∑ j : Fin L, v σ * (f j σ τ * v τ) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ σ : Spin1Cfg L, ∑ j : Fin L, ∑ τ : Spin1Cfg L, v σ * (f j σ τ * v τ) :=
          Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      _ = ∑ j : Fin L, ∑ σ : Spin1Cfg L, ∑ τ : Spin1Cfg L, v σ * (f j σ τ * v τ) :=
          Finset.sum_comm
      _ = ∑ j : Fin L, dotProduct v ((f j).mulVec v) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hbonds : dotProduct (mpsVec A L)
      ((∑ j : Fin L, (singleSite L j Sz_sz * singleSite L (nextSite hn3 j) Sz_sz +
        singleSite L j Sp_sz * singleSite L (nextSite hn3 j) Sm_sz +
        singleSite L j Sm_sz * singleSite L (nextSite hn3 j) Sp_sz)).mulVec (mpsVec A L)) =
      (L : ℝ) * Matrix.trace (O_Heis A * (T_mps A) ^ (L - 2)) := by
    rw [hsum_mv]
    have hterm : ∀ j : Fin L,
        dotProduct (mpsVec A L) ((singleSite L j Sz_sz * singleSite L (nextSite hn3 j) Sz_sz +
          singleSite L j Sp_sz * singleSite L (nextSite hn3 j) Sm_sz +
          singleSite L j Sm_sz * singleSite L (nextSite hn3 j) Sp_sz).mulVec (mpsVec A L)) =
        Matrix.trace (O_Heis A * (T_mps A) ^ (L - 2)) := fun j => by
      simp only [Matrix.add_mulVec, dotProduct_add]
      rw [spin1_mps_adj_expect hn3 A j Sz_sz Sz_sz,
        spin1_mps_adj_expect hn3 A j Sp_sz Sm_sz,
        spin1_mps_adj_expect hn3 A j Sm_sz Sp_sz]
      simp only [O_Heis, E_Sz, E_Sp, E_Sm, Matrix.add_mul, Matrix.trace_add]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have haniso : dotProduct (mpsVec A L) ((∑ j : Fin L, singleSite L j SzSq_sz).mulVec (mpsVec A L)) =
      (L : ℝ) * Matrix.trace ((E_SzSq A * T_mps A) * (T_mps A) ^ (L - 2)) := by
    rw [hsum_mv]
    have hterm : ∀ j : Fin L,
        dotProduct (mpsVec A L) ((singleSite L j SzSq_sz).mulVec (mpsVec A L)) =
        Matrix.trace ((E_SzSq A * T_mps A) * (T_mps A) ^ (L - 2)) := fun j => by
      rw [spin1_mps_singleSite_expect (by omega) A j SzSq_sz]
      have hpow : L - 1 = 1 + (L - 2) := by omega
      rw [hpow, pow_add, pow_one, ← Matrix.mul_assoc]; rfl
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnorm : dotProduct (mpsVec A L) (mpsVec A L) =
      Matrix.trace ((T_mps A * T_mps A) * (T_mps A) ^ (L - 2)) := by
    rw [spin1_mps_norm_eq_trace]
    have hpow : L = 2 + (L - 2) := by omega
    conv_lhs => rw [hpow, pow_add, sq]
  rw [hbonds, haniso, hnorm]
  have hB : Matrix.trace (B_shifted A D a * (T_mps A) ^ (L - 2)) =
      Matrix.trace (O_Heis A * (T_mps A) ^ (L - 2)) +
      D * Matrix.trace ((E_SzSq A * T_mps A) * (T_mps A) ^ (L - 2)) +
      a * Matrix.trace ((T_mps A * T_mps A) * (T_mps A) ^ (L - 2)) := by
    dsimp only [B_shifted]
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
  rw [hB]; ring

/-- **End-to-End Concrete `H_spin1` Variational Witness from MPS Transfer Traces**:
if `0 < Tr((T_mps A)^L)` and `Tr(B_shifted A D a * (T_mps A)^{L-2}) ≤ 0` (`3 ≤ L`),
then there exists a real Cartesian witness `ψ : Spin1Cfg L → ℝ` for `H_spin1 L hn D rotI`! -/
theorem exists_real_cart_rayleigh_of_mps_trace {χ L : ℕ} (hn3 : 3 ≤ L)
    (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) (D a : ℝ)
    (hnorm : 0 < Matrix.trace ((T_mps A) ^ L))
    (henergy : Matrix.trace (B_shifted A D a * (T_mps A) ^ (L - 2)) ≤ 0) :
    ∃ ψ : Spin1Cfg L → ℝ, 0 < dotProduct ψ ψ ∧
      dotProduct ψ ((H_spin1 L hn3 D rotI).mulVec ψ) + (a * (L : ℝ)) * dotProduct ψ ψ ≤ 0 := by
  refine exists_real_cart_rayleigh_of_sz hn3 D a (mpsVec A L) ?_ ?_
  · rw [spin1_mps_norm_eq_trace]; exact hnorm
  · rw [spin1_mps_energy_eq_trace hn3 A D a]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg L) henergy

/-! ## Section 3: Zero-Square-Root `W`-Symmetry, `χ × χ` Bounds, and Integer `LDLᵀ + Gershgorin` -/

/-- Exact Frobenius trace identity: `Tr((T_mps A)^2) = ∑_{s,t} (Tr(A_s A_t))^2`. -/
theorem trace_T_mps_sq {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) :
    Matrix.trace (T_mps A * T_mps A) =
      ∑ s : Fin 3, ∑ t : Fin 3, (Matrix.trace (A s * A t)) ^ 2 := by
  unfold T_mps
  rw [Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, sq]

/-- Pure-algebraic weighted row-sum operator bound for any symmetric matrix `M` (`Mᵀ = M`):
if `u > 0`, `w > 0`, and `∀ i, ∑ j, |M i j| * u j ≤ C * (w i * u i)`, then
`∀ x, |xᵀ M x| ≤ C * ∑ i, w i * (x i)^2`. Zero square roots in proof! -/
theorem symm_quad_le_weighted_rowsum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (w u : ι → ℝ)
    (hu : ∀ i, 0 < u i) {C : ℝ}
    (hrow : ∀ i, ∑ j : ι, |M i j| * u j ≤ C * (w i * u i)) (x : ι → ℝ) :
    |dotProduct x (M.mulVec x)| ≤ C * ∑ i : ι, w i * (x i) ^ 2 := by
  have hstep1 : |dotProduct x (M.mulVec x)| ≤ ∑ i : ι, ∑ j : ι, |M i j| * (|x i| * |x j|) := by
    calc |dotProduct x (M.mulVec x)|
        = |∑ i : ι, ∑ j : ι, x i * M i j * x j| := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      _ ≤ ∑ i : ι, |∑ j : ι, x i * M i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, |x i * M i j * x j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : ι, ∑ j : ι, |M i j| * (|x i| * |x j|) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_mul]; ring
  have hamgm : ∀ i j : ι,
      2 * (|M i j| * (|x i| * |x j|)) ≤
        |M i j| * ((u j / u i) * (x i) ^ 2 + (u i / u j) * (x j) ^ 2) := fun i j => by
    have hui : 0 < u i := hu i
    have huj : 0 < u j := hu j
    have hsq : 0 ≤ (|x i| * u j - |x j| * u i) ^ 2 := sq_nonneg _
    have hdiv : 2 * (|x i| * |x j|) ≤ (u j / u i) * (x i) ^ 2 + (u i / u j) * (x j) ^ 2 := by
      have h1 : 2 * (|x i| * |x j|) * (u i * u j) ≤ (u j) ^ 2 * (x i) ^ 2 + (u i) ^ 2 * (x j) ^ 2 := by
        have hx1 : |x i| ^ 2 = (x i) ^ 2 := sq_abs (x i)
        have hx2 : |x j| ^ 2 = (x j) ^ 2 := sq_abs (x j)
        nlinarith
      have hpos : 0 < u i * u j := mul_pos hui huj
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      have h2 : (u j * (x i) ^ 2 / u i + u i * (x j) ^ 2 / u j) * (u i * u j) =
          (u j) ^ 2 * (x i) ^ 2 + (u i) ^ 2 * (x j) ^ 2 := by
        field_simp
      nlinarith
    have hm : 0 ≤ |M i j| := abs_nonneg _
    nlinarith
  have hsum2 : 2 * ∑ i : ι, ∑ j : ι, |M i j| * (|x i| * |x j|) ≤
      2 * (C * ∑ i : ι, w i * (x i) ^ 2) := by
    calc 2 * ∑ i : ι, ∑ j : ι, |M i j| * (|x i| * |x j|)
        = ∑ i : ι, ∑ j : ι, 2 * (|M i j| * (|x i| * |x j|)) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ i : ι, ∑ j : ι, |M i j| * ((u j / u i) * (x i) ^ 2 + (u i / u j) * (x j) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hamgm i j
      _ = (∑ i : ι, ∑ j : ι, |M i j| * (u j / u i) * (x i) ^ 2) +
          (∑ i : ι, ∑ j : ι, |M i j| * (u i / u j) * (x j) ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc]
      _ = 2 * ∑ i : ι, (x i) ^ 2 * ((∑ j : ι, |M i j| * u j) / u i) := by
          have hsym : (∑ i : ι, ∑ j : ι, |M i j| * (u i / u j) * (x j) ^ 2) =
              ∑ i : ι, ∑ j : ι, |M i j| * (u j / u i) * (x i) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hMij : M j i = M i j := by
              have := congrFun (congrFun hM i) j
              simpa [Matrix.transpose_apply] using this
            rw [hMij]
          rw [hsym, ← two_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 * ∑ i : ι, (x i) ^ 2 * (C * w i) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [div_le_iff₀ (hu i)]
          have hri := hrow i
          linarith
      _ = 2 * (C * ∑ i : ι, w i * (x i) ^ 2) := by
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- Symmetric `W`-similarity operator `simOfW w M`: `(D⁻¹ M D)_{ij} = M_{ij} √(w_j) / √(w_i)`. -/
noncomputable def simOfW {ι : Type*} (w : ι → ℝ) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => M i j * (Real.sqrt (w j) / Real.sqrt (w i))

lemma simOfW_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (M : Matrix ι ι ℝ)
    (hW : ∀ i j, M i j * w j = w i * M j i) :
    (simOfW w M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, simOfW, Matrix.of_apply]
  have hsi : 0 < Real.sqrt (w i) := Real.sqrt_pos.mpr (hw i)
  have hsj : 0 < Real.sqrt (w j) := Real.sqrt_pos.mpr (hw j)
  have hsqi : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i).le
  have h1 := hW i j
  have hsi_ne : Real.sqrt (w i) ≠ 0 := hsi.ne'
  have hsj_ne : Real.sqrt (w j) ≠ 0 := hsj.ne'
  field_simp
  rw [Real.sq_sqrt (hw i).le, Real.sq_sqrt (hw j).le]
  linarith

lemma simOfW_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (A B : Matrix ι ι ℝ) :
    simOfW w A * simOfW w B = simOfW w (A * B) := by
  ext i j
  simp only [simOfW, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsk : Real.sqrt (w k) ≠ 0 := (Real.sqrt_pos.mpr (hw k)).ne'
  field_simp

lemma simOfW_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) : simOfW w 1 = 1 := by
  ext i j
  simp only [simOfW, Matrix.of_apply, Matrix.one_apply]
  split_ifs with h
  · subst h; rw [one_mul, div_self (Real.sqrt_pos.mpr (hw i)).ne']
  · simp

lemma simOfW_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (A : Matrix ι ι ℝ) :
    ∀ k : ℕ, (simOfW w A) ^ k = simOfW w (A ^ k)
  | 0 => by simp [simOfW_one w hw]
  | k + 1 => by rw [pow_succ, pow_succ, simOfW_pow w hw A k, simOfW_mul w hw]

lemma trace_simOfW {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (A : Matrix ι ι ℝ) :
    Matrix.trace (simOfW w A) = Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag, simOfW, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_self (Real.sqrt_pos.mpr (hw i)).ne', mul_one]

/-- **Zero-Square-Root Operator-Norm Bound for `W`-Symmetric `B`**:
if `∀ i j, B i j * w j = w i * B j i`, `w > 0`, `p > 0`, and `∀ i, ∑ j, |B i j| * p j ≤ C * p i`,
then for ALL `x : ι → ℝ`, `|xᵀ (simOfW w B) x| ≤ C * ‖x‖^2`! -/
theorem simOfW_quad_le_of_rowsum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w p : ι → ℝ) (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 < p i)
    (B : Matrix ι ι ℝ) (hW : ∀ i j, B i j * w j = w i * B j i)
    {C : ℝ} (hrow : ∀ i, ∑ j : ι, |B i j| * p j ≤ C * p i) (x : ι → ℝ) :
    |dotProduct x ((simOfW w B).mulVec x)| ≤ C * dotProduct x x := by
  have hsymm : (simOfW w B)ᵀ = simOfW w B := by
    have h := simOfW_isHermitian w hw B hW
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  let u : ι → ℝ := fun i => p i / Real.sqrt (w i)
  have hu : ∀ i, 0 < u i := fun i => div_pos (hp i) (Real.sqrt_pos.mpr (hw i))
  have hrow' : ∀ i, ∑ j : ι, |(simOfW w B) i j| * u j ≤ C * (1 * u i) := fun i => by
    have hsi : 0 < Real.sqrt (w i) := Real.sqrt_pos.mpr (hw i)
    have heq : ∑ j : ι, |(simOfW w B) i j| * u j = (∑ j : ι, |B i j| * p j) / Real.sqrt (w i) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsj : 0 < Real.sqrt (w j) := Real.sqrt_pos.mpr (hw j)
      simp only [simOfW, Matrix.of_apply, u, abs_mul, abs_div, abs_of_pos hsj, abs_of_pos hsi]
      field_simp
    rw [heq, one_mul, show C * u i = (C * p i) / Real.sqrt (w i) by dsimp [u]; ring]
    exact div_le_div_of_nonneg_right (hrow i) hsi.le
  have hres := symm_quad_le_weighted_rowsum (simOfW w B) hsymm (fun _ => 1) u hu hrow' x
  simpa [dotProduct, sq] using hres

/-- Symmetrized shifted energy operator `O_Heis + (D/2)(E_SzSq T + T E_SzSq) + a T^2`,
which has the EXACT same trace against `T^k` and is ALWAYS `W`-symmetric for ALL `D ∈ ℝ`! -/
noncomputable def B_shifted_symm {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) (D a : ℝ) :
    Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ :=
  O_Heis A + (D / 2) • (E_SzSq A * T_mps A + T_mps A * E_SzSq A) + a • (T_mps A * T_mps A)

lemma trace_B_shifted_symm_eq {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) (D a : ℝ) (k : ℕ) :
    Matrix.trace (B_shifted_symm A D a * (T_mps A) ^ k) =
      Matrix.trace (B_shifted A D a * (T_mps A) ^ k) := by
  have hcomm : Matrix.trace (T_mps A * E_SzSq A * (T_mps A) ^ k) =
      Matrix.trace (E_SzSq A * T_mps A * (T_mps A) ^ k) := by
    calc Matrix.trace (T_mps A * E_SzSq A * (T_mps A) ^ k)
        = Matrix.trace (T_mps A * (E_SzSq A * (T_mps A) ^ k)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((E_SzSq A * (T_mps A) ^ k) * T_mps A) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (E_SzSq A * ((T_mps A) ^ k * T_mps A)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (E_SzSq A * (T_mps A * (T_mps A) ^ k)) := by rw [pow_mul_comm']
      _ = Matrix.trace (E_SzSq A * T_mps A * (T_mps A) ^ k) := by rw [Matrix.mul_assoc]
  simp only [B_shifted_symm, B_shifted, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, hcomm]
  ring

/-- Kronecker-product `W`-symmetry of `T_mps` and `B_shifted_symm` purely from `χ × χ` relations! -/
theorem wSymm_of_A_rel {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) (w : Fin χ → ℝ)
    (h1 : ∀ i j, A 1 i j * w j = w i * A 1 j i)
    (h02 : ∀ i j, A 0 i j * w j = -(w i * A 2 j i)) :
    let w2 : Fin χ × Fin χ → ℝ := fun p => w p.1 * w p.2
    (∀ p q, T_mps A p q * w2 q = w2 p * T_mps A q p) ∧
    (∀ D a p q, B_shifted_symm A D a p q * w2 q = w2 p * B_shifted_symm A D a q p) := by
  intro w2
  have h20 : ∀ i j, A 2 i j * w j = -(w i * A 0 j i) := fun i j => by
    have := h02 j i; linarith
  have hkron_s : ∀ (s s' t t' : Fin 3),
      (∀ i j, A s i j * w j = w i * A s' j i) →
      (∀ i j, A t i j * w j = w i * A t' j i) →
      ∀ p q, ((A s) ⊗ₖ (A t)) p q * w2 q = w2 p * ((A s') ⊗ₖ (A t')) q p := fun s s' t t' hs ht p q => by
    simp only [Matrix.kroneckerMap_apply, w2]
    have hA := hs p.1 q.1
    have hB := ht p.2 q.2
    calc A s p.1 q.1 * A t p.2 q.2 * (w q.1 * w q.2)
        = (A s p.1 q.1 * w q.1) * (A t p.2 q.2 * w q.2) := by ring
      _ = (w p.1 * A s' q.1 p.1) * (w p.2 * A t' q.2 p.2) := by rw [hA, hB]
      _ = w p.1 * w p.2 * (A s' q.1 p.1 * A t' q.2 p.2) := by ring
  have hkron_neg : ∀ (s s' t t' : Fin 3),
      (∀ i j, A s i j * w j = -(w i * A s' j i)) →
      (∀ i j, A t i j * w j = -(w i * A t' j i)) →
      ∀ p q, ((A s) ⊗ₖ (A t)) p q * w2 q = w2 p * ((A s') ⊗ₖ (A t')) q p := fun s s' t t' hs ht p q => by
    simp only [Matrix.kroneckerMap_apply, w2]
    have hA := hs p.1 q.1
    have hB := ht p.2 q.2
    calc A s p.1 q.1 * A t p.2 q.2 * (w q.1 * w q.2)
        = (A s p.1 q.1 * w q.1) * (A t p.2 q.2 * w q.2) := by ring
      _ = (-(w p.1 * A s' q.1 p.1)) * (-(w p.2 * A t' q.2 p.2)) := by rw [hA, hB]
      _ = w p.1 * w p.2 * (A s' q.1 p.1 * A t' q.2 p.2) := by ring
  have hkron_mix : ∀ (s s' t t' : Fin 3),
      (∀ i j, A s i j * w j = -(w i * A s' j i)) →
      (∀ i j, A t i j * w j = w i * A t' j i) →
      ∀ p q, ((A s) ⊗ₖ (A t)) p q * w2 q = -(w2 p * ((A s') ⊗ₖ (A t')) q p) := fun s s' t t' hs ht p q => by
    simp only [Matrix.kroneckerMap_apply, w2]
    have hA := hs p.1 q.1
    have hB := ht p.2 q.2
    calc A s p.1 q.1 * A t p.2 q.2 * (w q.1 * w q.2)
        = (A s p.1 q.1 * w q.1) * (A t p.2 q.2 * w q.2) := by ring
      _ = (-(w p.1 * A s' q.1 p.1)) * (w p.2 * A t' q.2 p.2) := by rw [hA, hB]
      _ = -(w p.1 * w p.2 * (A s' q.1 p.1 * A t' q.2 p.2)) := by ring
  have hkron_mix2 : ∀ (s s' t t' : Fin 3),
      (∀ i j, A s i j * w j = w i * A s' j i) →
      (∀ i j, A t i j * w j = -(w i * A t' j i)) →
      ∀ p q, ((A s) ⊗ₖ (A t)) p q * w2 q = -(w2 p * ((A s') ⊗ₖ (A t')) q p) := fun s s' t t' hs ht p q => by
    simp only [Matrix.kroneckerMap_apply, w2]
    have hA := hs p.1 q.1
    have hB := ht p.2 q.2
    calc A s p.1 q.1 * A t p.2 q.2 * (w q.1 * w q.2)
        = (A s p.1 q.1 * w q.1) * (A t p.2 q.2 * w q.2) := by ring
      _ = (w p.1 * A s' q.1 p.1) * (-(w p.2 * A t' q.2 p.2)) := by rw [hA, hB]
      _ = -(w p.1 * w p.2 * (A s' q.1 p.1 * A t' q.2 p.2)) := by ring
  have hT : ∀ p q, T_mps A p q * w2 q = w2 p * T_mps A q p := fun p q => by
    simp only [T_mps, Matrix.sum_apply, Fin.sum_univ_three]
    have h00 := hkron_neg 0 2 0 2 h02 h02 p q
    have h11 := hkron_s 1 1 1 1 h1 h1 p q
    have h22 := hkron_neg 2 0 2 0 h20 h20 p q
    linarith
  have hSz : ∀ p q, E_Sz A p q * w2 q = -(w2 p * E_Sz A q p) := fun p q => by
    have hE : E_Sz A = (A 0) ⊗ₖ (A 0) - (A 2) ⊗ₖ (A 2) := by
      simp [E_Sz, E_op, Sz_sz, Fin.sum_univ_three]; abel
    rw [hE]; simp only [Matrix.sub_apply]
    have h00 := hkron_neg 0 2 0 2 h02 h02 p q
    have h22 := hkron_neg 2 0 2 0 h20 h20 p q
    linarith
  have hSzSq : ∀ p q, E_SzSq A p q * w2 q = w2 p * E_SzSq A q p := fun p q => by
    have hE : E_SzSq A = (A 0) ⊗ₖ (A 0) + (A 2) ⊗ₖ (A 2) := by
      simp [E_SzSq, E_op, SzSq_sz, Fin.sum_univ_three]
    rw [hE]; simp only [Matrix.add_apply]
    have h00 := hkron_neg 0 2 0 2 h02 h02 p q
    have h22 := hkron_neg 2 0 2 0 h20 h20 p q
    linarith
  have hSpSm : ∀ p q, E_Sp A p q * w2 q = -(w2 p * E_Sm A q p) := fun p q => by
    have hEp : E_Sp A = (A 0) ⊗ₖ (A 1) + (A 1) ⊗ₖ (A 2) := by
      simp [E_Sp, E_op, Sp_sz, Fin.sum_univ_three]
    have hEm : E_Sm A = (A 1) ⊗ₖ (A 0) + (A 2) ⊗ₖ (A 1) := by
      simp [E_Sm, E_op, Sm_sz, Fin.sum_univ_three]
    rw [hEp, hEm]; simp only [Matrix.add_apply]
    have h01 := hkron_mix 0 2 1 1 h02 h1 p q
    have h12 := hkron_mix2 1 1 2 0 h1 h20 p q
    linarith
  have hSmSp : ∀ p q, E_Sm A p q * w2 q = -(w2 p * E_Sp A q p) := fun p q => by
    have := hSpSm q p; linarith
  have hprod_adj : ∀ (P P' Q Q' : Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ) (s1 s2 : ℝ),
      (∀ p q, P p q * w2 q = s1 * (w2 p * P' q p)) →
      (∀ p q, Q p q * w2 q = s2 * (w2 p * Q' q p)) →
      ∀ p q, (P * Q) p q * w2 q = (s1 * s2) * (w2 p * (Q' * P') q p) := fun P P' Q Q' s1 s2 hP hQ p q => by
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    calc P p r * Q r q * w2 q
        = P p r * (Q r q * w2 q) := by ring
      _ = P p r * (s2 * (w2 r * Q' q r)) := by rw [hQ r q]
      _ = s2 * (P p r * w2 r) * Q' q r := by ring
      _ = s2 * (s1 * (w2 p * P' r p)) * Q' q r := by rw [hP p r]
      _ = s1 * s2 * (w2 p * (Q' q r * P' r p)) := by ring
  refine ⟨hT, fun D a p q => ?_⟩
  have hSz2 := hprod_adj (E_Sz A) (E_Sz A) (E_Sz A) (E_Sz A) (-1) (-1)
    (fun x y => by linarith [hSz x y]) (fun x y => by linarith [hSz x y]) p q
  have hSpSm2 := hprod_adj (E_Sp A) (E_Sm A) (E_Sm A) (E_Sp A) (-1) (-1)
    (fun x y => by linarith [hSpSm x y]) (fun x y => by linarith [hSmSp x y]) p q
  have hSmSp2 := hprod_adj (E_Sm A) (E_Sp A) (E_Sp A) (E_Sm A) (-1) (-1)
    (fun x y => by linarith [hSmSp x y]) (fun x y => by linarith [hSpSm x y]) p q
  have hT2 := hprod_adj (T_mps A) (T_mps A) (T_mps A) (T_mps A) 1 1
    (fun x y => by linarith [hT x y]) (fun x y => by linarith [hT x y]) p q
  have hVT := hprod_adj (E_SzSq A) (E_SzSq A) (T_mps A) (T_mps A) 1 1
    (fun x y => by linarith [hSzSq x y]) (fun x y => by linarith [hT x y]) p q
  have hTV := hprod_adj (T_mps A) (T_mps A) (E_SzSq A) (E_SzSq A) 1 1
    (fun x y => by linarith [hT x y]) (fun x y => by linarith [hSzSq x y]) p q
  simp only [B_shifted_symm, O_Heis, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination hSz2 + hSpSm2 + hSmSp2 + (D / 2) * (hVT + hTV) + a * hT2

/-- Spin-`z` eigenvalue `m_sz : Fin 3 → ℝ` (`0 ↦ +1, 1 ↦ 0, 2 ↦ -1`). -/
def m_sz : Fin 3 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => -1

/-- Exact `χ × χ` factorized formula for `B_shifted_symm A D a` as a sum of Kronecker products
of the 9 `χ × χ` products `A s * A t`! -/
lemma B_shifted_symm_eq_kron_sum {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) (D a : ℝ) :
    B_shifted_symm A D a =
      (∑ s : Fin 3, ∑ t : Fin 3,
        (m_sz s * m_sz t + (D / 2) * ((m_sz s) ^ 2 + (m_sz t) ^ 2) + a) •
          ((A s * A t) ⊗ₖ (A s * A t))) +
      (((A 0 * A 1) ⊗ₖ (A 1 * A 0) + (A 1 * A 0) ⊗ₖ (A 0 * A 1)) +
       ((A 1 * A 2) ⊗ₖ (A 2 * A 1) + (A 2 * A 1) ⊗ₖ (A 1 * A 2)) +
       ((A 0 * A 2) ⊗ₖ (A 1 * A 1) + (A 1 * A 1) ⊗ₖ (A 0 * A 2)) +
       ((A 1 * A 1) ⊗ₖ (A 2 * A 0) + (A 2 * A 0) ⊗ₖ (A 1 * A 1))) := by
  let M : Fin 3 → Fin 3 → Matrix (Fin χ) (Fin χ) ℝ := fun s t => A s * A t
  have hSz : E_Sz A = (A 0) ⊗ₖ (A 0) - (A 2) ⊗ₖ (A 2) := by
    simp [E_Sz, E_op, Sz_sz, Fin.sum_univ_three]; abel
  have hSp : E_Sp A = (A 0) ⊗ₖ (A 1) + (A 1) ⊗ₖ (A 2) := by
    simp [E_Sp, E_op, Sp_sz, Fin.sum_univ_three]
  have hSm : E_Sm A = (A 1) ⊗ₖ (A 0) + (A 2) ⊗ₖ (A 1) := by
    simp [E_Sm, E_op, Sm_sz, Fin.sum_univ_three]
  have hSzSq : E_SzSq A = (A 0) ⊗ₖ (A 0) + (A 2) ⊗ₖ (A 2) := by
    simp [E_SzSq, E_op, SzSq_sz, Fin.sum_univ_three]
  have hT : T_mps A = (A 0) ⊗ₖ (A 0) + (A 1) ⊗ₖ (A 1) + (A 2) ⊗ₖ (A 2) := by
    simp [T_mps, Fin.sum_univ_three]
  have hSz2 : E_Sz A * E_Sz A =
      (M 0 0 ⊗ₖ M 0 0) - (M 0 2 ⊗ₖ M 0 2) - (M 2 0 ⊗ₖ M 2 0) + (M 2 2 ⊗ₖ M 2 2) := by
    rw [hSz, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    dsimp only [M]; abel
  have hSpSm : E_Sp A * E_Sm A =
      (M 0 1 ⊗ₖ M 1 0) + (M 0 2 ⊗ₖ M 1 1) + (M 1 1 ⊗ₖ M 2 0) + (M 1 2 ⊗ₖ M 2 1) := by
    rw [hSp, hSm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    dsimp only [M]; abel
  have hSmSp : E_Sm A * E_Sp A =
      (M 1 0 ⊗ₖ M 0 1) + (M 1 1 ⊗ₖ M 0 2) + (M 2 0 ⊗ₖ M 1 1) + (M 2 1 ⊗ₖ M 1 2) := by
    rw [hSm, hSp, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    dsimp only [M]; abel
  have hVT : E_SzSq A * T_mps A =
      (M 0 0 ⊗ₖ M 0 0) + (M 0 1 ⊗ₖ M 0 1) + (M 0 2 ⊗ₖ M 0 2) +
      (M 2 0 ⊗ₖ M 2 0) + (M 2 1 ⊗ₖ M 2 1) + (M 2 2 ⊗ₖ M 2 2) := by
    rw [hSzSq, hT, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    dsimp only [M]; abel
  have hTV : T_mps A * E_SzSq A =
      (M 0 0 ⊗ₖ M 0 0) + (M 0 2 ⊗ₖ M 0 2) + (M 1 0 ⊗ₖ M 1 0) +
      (M 1 2 ⊗ₖ M 1 2) + (M 2 0 ⊗ₖ M 2 0) + (M 2 2 ⊗ₖ M 2 2) := by
    rw [hT, hSzSq, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    dsimp only [M]; abel
  have hT2 : T_mps A * T_mps A = ∑ s : Fin 3, ∑ t : Fin 3, (M s t ⊗ₖ M s t) := by
    unfold T_mps
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Matrix.mul_kronecker_mul]
  unfold B_shifted_symm O_Heis
  rw [hSz2, hSpSm, hSmSp, hVT, hTV, hT2]
  simp only [Fin.sum_univ_three, m_sz]
  dsimp only [M]
  module

/-- **Zero-`χ^2 × χ^2` Factorized Row-Sum Bound on `B_shifted_symm`**:
from `p`-weighted row-sum bounds `m2n s t ≥ 0` on the 9 `χ × χ` products `A s * A t`,
bounds the `(p ⊗ p)`-weighted row sum of `B_shifted_symm A D a` directly! -/
theorem B_shifted_symm_rowsum_bound {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) (D a : ℝ)
    (p : Fin χ → ℝ) (hp : ∀ i, 0 < p i) (m2n : Fin 3 → Fin 3 → ℝ)
    (hm2n : ∀ s t i, ∑ j : Fin χ, |(A s * A t) i j| * p j ≤ m2n s t * p i)
    (q_idx : Fin χ × Fin χ) :
    ∑ r : Fin χ × Fin χ, |B_shifted_symm A D a q_idx r| * (p r.1 * p r.2) ≤
      ((∑ s : Fin 3, ∑ t : Fin 3,
          |m_sz s * m_sz t + (D / 2) * ((m_sz s) ^ 2 + (m_sz t) ^ 2) + a| * (m2n s t) ^ 2) +
       2 * (m2n 0 1 * m2n 1 0 + m2n 1 2 * m2n 2 1 + m2n 0 2 * m2n 1 1 + m2n 1 1 * m2n 2 0)) *
      (p q_idx.1 * p q_idx.2) := by
  have hm2n_nn : ∀ s t, 0 ≤ m2n s t := fun s t => by
    by_cases hχ : 0 < χ
    · let i0 : Fin χ := ⟨0, hχ⟩
      have h0 : 0 ≤ ∑ j : Fin χ, |(A s * A t) i0 j| * p j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hp j).le
      have hle := hm2n s t i0
      nlinarith [hp i0]
    · exact absurd q_idx.1.isLt (by omega)
  have hkron_bound : ∀ (s t u v : Fin 3),
      ∑ r : Fin χ × Fin χ, |((A s * A t) ⊗ₖ (A u * A v)) q_idx r| * (p r.1 * p r.2) ≤
        (m2n s t * m2n u v) * (p q_idx.1 * p q_idx.2) := fun s t u v => by
    rw [Fintype.sum_prod_type]
    have hfac : (∑ r1 : Fin χ, ∑ r2 : Fin χ,
        |((A s * A t) ⊗ₖ (A u * A v)) q_idx (r1, r2)| * (p r1 * p r2)) =
        (∑ r1 : Fin χ, |(A s * A t) q_idx.1 r1| * p r1) *
        (∑ r2 : Fin χ, |(A u * A v) q_idx.2 r2| * p r2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r2 _ => ?_
      simp only [Matrix.kroneckerMap_apply, abs_mul]; ring
    rw [hfac]
    have h1 := hm2n s t q_idx.1
    have h2 := hm2n u v q_idx.2
    have h1nn : 0 ≤ ∑ r1 : Fin χ, |(A s * A t) q_idx.1 r1| * p r1 :=
      Finset.sum_nonneg fun r1 _ => mul_nonneg (abs_nonneg _) (hp r1).le
    have h2nn : 0 ≤ m2n u v * p q_idx.2 := mul_nonneg (hm2n_nn u v) (hp q_idx.2).le
    calc (∑ r1 : Fin χ, |(A s * A t) q_idx.1 r1| * p r1) *
          (∑ r2 : Fin χ, |(A u * A v) q_idx.2 r2| * p r2)
        ≤ (m2n s t * p q_idx.1) * (m2n u v * p q_idx.2) :=
          mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (hp _).le)
            (mul_nonneg (hm2n_nn s t) (hp q_idx.1).le)
      _ = (m2n s t * m2n u v) * (p q_idx.1 * p q_idx.2) := by ring
  have hadd_le : ∀ (X Y : Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ),
      ∑ r : Fin χ × Fin χ, |(X + Y) q_idx r| * (p r.1 * p r.2) ≤
        (∑ r : Fin χ × Fin χ, |X q_idx r| * (p r.1 * p r.2)) +
        (∑ r : Fin χ × Fin χ, |Y q_idx r| * (p r.1 * p r.2)) := fun X Y => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have hp_nn : 0 ≤ p r.1 * p r.2 := mul_nonneg (hp r.1).le (hp r.2).le
    have htri : |X q_idx r + Y q_idx r| ≤ |X q_idx r| + |Y q_idx r| := abs_add_le _ _
    simp only [Matrix.add_apply]; nlinarith
  have hsmul_eq : ∀ (c : ℝ) (X : Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ),
      ∑ r : Fin χ × Fin χ, |(c • X) q_idx r| * (p r.1 * p r.2) =
        |c| * ∑ r : Fin χ × Fin χ, |X q_idx r| * (p r.1 * p r.2) := fun c X => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul]; ring
  rw [B_shifted_symm_eq_kron_sum]
  have hsum_le : ∀ (F : Fin 3 → Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ),
      ∑ r : Fin χ × Fin χ, |(∑ x : Fin 3, F x) q_idx r| * (p r.1 * p r.2) ≤
        ∑ x : Fin 3, ∑ r : Fin χ × Fin χ, |F x q_idx r| * (p r.1 * p r.2) := by
    intro F
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← Finset.sum_mul, Matrix.sum_apply]
    exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
      (mul_nonneg (hp r.1).le (hp r.2).le)
  have hpart1 : ∑ r : Fin χ × Fin χ,
      |(∑ s : Fin 3, ∑ t : Fin 3,
          (m_sz s * m_sz t + (D / 2) * ((m_sz s) ^ 2 + (m_sz t) ^ 2) + a) •
            ((A s * A t) ⊗ₖ (A s * A t))) q_idx r| * (p r.1 * p r.2) ≤
      (∑ s : Fin 3, ∑ t : Fin 3,
          |m_sz s * m_sz t + (D / 2) * ((m_sz s) ^ 2 + (m_sz t) ^ 2) + a| * (m2n s t) ^ 2) *
        (p q_idx.1 * p q_idx.2) := by
    refine (hsum_le (fun s => ∑ t : Fin 3,
      (m_sz s * m_sz t + (D / 2) * ((m_sz s) ^ 2 + (m_sz t) ^ 2) + a) •
        ((A s * A t) ⊗ₖ (A s * A t)))).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    refine (hsum_le (fun t =>
      (m_sz s * m_sz t + (D / 2) * ((m_sz s) ^ 2 + (m_sz t) ^ 2) + a) •
        ((A s * A t) ⊗ₖ (A s * A t)))).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [hsmul_eq]
    have hk := hkron_bound s t s t
    have hc : 0 ≤ |m_sz s * m_sz t + (D / 2) * ((m_sz s) ^ 2 + (m_sz t) ^ 2) + a| := abs_nonneg _
    calc |m_sz s * m_sz t + (D / 2) * ((m_sz s) ^ 2 + (m_sz t) ^ 2) + a| *
          ∑ r : Fin χ × Fin χ, |((A s * A t) ⊗ₖ (A s * A t)) q_idx r| * (p r.1 * p r.2)
        ≤ |m_sz s * m_sz t + (D / 2) * ((m_sz s) ^ 2 + (m_sz t) ^ 2) + a| *
          (m2n s t * m2n s t * (p q_idx.1 * p q_idx.2)) := mul_le_mul_of_nonneg_left hk hc
      _ = |m_sz s * m_sz t + (D / 2) * ((m_sz s) ^ 2 + (m_sz t) ^ 2) + a| * (m2n s t) ^ 2 *
          (p q_idx.1 * p q_idx.2) := by ring
  have h1 := hadd_le (∑ s : Fin 3, ∑ t : Fin 3,
      (m_sz s * m_sz t + (D / 2) * ((m_sz s) ^ 2 + (m_sz t) ^ 2) + a) •
        ((A s * A t) ⊗ₖ (A s * A t)))
    (((A 0 * A 1) ⊗ₖ (A 1 * A 0) + (A 1 * A 0) ⊗ₖ (A 0 * A 1)) +
     ((A 1 * A 2) ⊗ₖ (A 2 * A 1) + (A 2 * A 1) ⊗ₖ (A 1 * A 2)) +
     ((A 0 * A 2) ⊗ₖ (A 1 * A 1) + (A 1 * A 1) ⊗ₖ (A 0 * A 2)) +
     ((A 1 * A 1) ⊗ₖ (A 2 * A 0) + (A 2 * A 0) ⊗ₖ (A 1 * A 1)))
  have h2 := hadd_le (((A 0 * A 1) ⊗ₖ (A 1 * A 0) + (A 1 * A 0) ⊗ₖ (A 0 * A 1)) +
     ((A 1 * A 2) ⊗ₖ (A 2 * A 1) + (A 2 * A 1) ⊗ₖ (A 1 * A 2)) +
     ((A 0 * A 2) ⊗ₖ (A 1 * A 1) + (A 1 * A 1) ⊗ₖ (A 0 * A 2)))
    (((A 1 * A 1) ⊗ₖ (A 2 * A 0) + (A 2 * A 0) ⊗ₖ (A 1 * A 1)))
  have h3 := hadd_le (((A 0 * A 1) ⊗ₖ (A 1 * A 0) + (A 1 * A 0) ⊗ₖ (A 0 * A 1)) +
     ((A 1 * A 2) ⊗ₖ (A 2 * A 1) + (A 2 * A 1) ⊗ₖ (A 1 * A 2)))
    (((A 0 * A 2) ⊗ₖ (A 1 * A 1) + (A 1 * A 1) ⊗ₖ (A 0 * A 2)))
  have h4 := hadd_le (((A 0 * A 1) ⊗ₖ (A 1 * A 0) + (A 1 * A 0) ⊗ₖ (A 0 * A 1)))
    (((A 1 * A 2) ⊗ₖ (A 2 * A 1) + (A 2 * A 1) ⊗ₖ (A 1 * A 2)))
  have h5a := hadd_le ((A 0 * A 1) ⊗ₖ (A 1 * A 0)) ((A 1 * A 0) ⊗ₖ (A 0 * A 1))
  have h5b := hadd_le ((A 1 * A 2) ⊗ₖ (A 2 * A 1)) ((A 2 * A 1) ⊗ₖ (A 1 * A 2))
  have h5c := hadd_le ((A 0 * A 2) ⊗ₖ (A 1 * A 1)) ((A 1 * A 1) ⊗ₖ (A 0 * A 2))
  have h5d := hadd_le ((A 1 * A 1) ⊗ₖ (A 2 * A 0)) ((A 2 * A 0) ⊗ₖ (A 1 * A 1))
  linarith only [hpart1, h1, h2, h3, h4, h5a, h5b, h5c, h5d,
    hkron_bound 0 1 1 0, hkron_bound 1 0 0 1, hkron_bound 1 2 2 1, hkron_bound 2 1 1 2,
    hkron_bound 0 2 1 1, hkron_bound 1 1 0 2, hkron_bound 1 1 2 0, hkron_bound 2 0 1 1]

/-- **Exact Integer Cholesky + Gershgorin PSD Lemma (`psd_of_chol_gersh`)**:
if `M` is symmetric (`Mᵀ = M`), `scale > 0`, and `R := scale • M - L * Lᵀ` is diagonally dominant
(`∀ i, ∑ j ≠ i, |R i j| ≤ R i i`), then `∀ x, 0 ≤ xᵀ M x`! Zero square roots! -/
theorem psd_of_chol_gersh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M L : Matrix ι ι ℝ) (hM : Mᵀ = M) {scale : ℝ} (hscale : 0 < scale)
    (hgersh : ∀ i : ι,
      ∑ j ∈ Finset.univ.erase i, |scale * M i j - ∑ k : ι, L i k * L j k| ≤
        scale * M i i - ∑ k : ι, L i k * L i k) (x : ι → ℝ) :
    0 ≤ dotProduct x (M.mulVec x) := by
  let R : Matrix ι ι ℝ := Matrix.of fun i j => scale * M i j - ∑ k : ι, L i k * L j k
  have hR_symm : Rᵀ = R := by
    ext i j; simp only [R, Matrix.transpose_apply, Matrix.of_apply]
    have hMij : M j i = M i j := by
      have := congrFun (congrFun hM i) j; simpa [Matrix.transpose_apply] using this
    rw [hMij]; congr 1; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hR_psd : 0 ≤ dotProduct x (R.mulVec x) := by
    -- 2 * xᵀ R x = 2 ∑_i (R_ii - ∑_{j≠i} |R_ij|) x_i^2 + ∑_i ∑_{j≠i} (|R_ij| (x_i^2 + x_j^2) + 2 R_ij x_i x_j) ≥ 0
    have hdecomp : 2 * dotProduct x (R.mulVec x) =
        2 * (∑ i : ι, (R i i - ∑ j ∈ Finset.univ.erase i, |R i j|) * (x i) ^ 2) +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (|R i j| * (x i) ^ 2 + 2 * R i j * x i * x j + |R i j| * (x j) ^ 2) := by
      have hsym_sum : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |R i j| * (x j) ^ 2 =
          ∑ i : ι, (∑ j ∈ Finset.univ.erase i, |R i j|) * (x i) ^ 2 := by
        have h1 : ∀ f : ι → ι → ℝ, (∑ i : ι, ∑ j ∈ Finset.univ.erase i, f i j) =
            ∑ i : ι, ∑ j : ι, if j = i then 0 else f i j := fun f =>
          Finset.sum_congr rfl fun i _ => by
            rw [← Finset.add_sum_erase Finset.univ (fun j => if j = i then (0 : ℝ) else f i j) (Finset.mem_univ i)]
            simp only [ite_true, zero_add]
            exact Finset.sum_congr rfl fun j hj => by
              rw [ite_eq_right_iff.mpr fun h => False.elim ((Finset.mem_erase.mp hj).1 h)]
        rw [h1, Finset.sum_comm]
        have h2 : ∑ j : ι, ∑ i : ι, (if j = i then (0 : ℝ) else |R i j| * (x j) ^ 2) =
            ∑ i : ι, ∑ j : ι, (if j = i then (0 : ℝ) else |R i j| * (x i) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · subst hji; simp
          · have hij : i ≠ j := Ne.symm hji
            rw [ite_eq_right_iff.mpr fun h => False.elim (hij h),
              ite_eq_right_iff.mpr fun h => False.elim (hji h)]
            have hRij : R j i = R i j := by
              have := congrFun (congrFun hR_symm i) j; simpa [Matrix.transpose_apply] using this
            rw [hRij]
        rw [h2, ← h1]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
      have hdot : dotProduct x (R.mulVec x) =
          (∑ i : ι, R i i * (x i) ^ 2) + ∑ i : ι, ∑ j ∈ Finset.univ.erase i, R i j * x i * x j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ => by ring
      have hsplit : ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
            (|R i j| * (x i) ^ 2 + 2 * R i j * x i * x j + |R i j| * (x j) ^ 2) =
          (∑ i : ι, (∑ j ∈ Finset.univ.erase i, |R i j|) * (x i) ^ 2) +
          2 * (∑ i : ι, ∑ j ∈ Finset.univ.erase i, R i j * x i * x j) +
          (∑ i : ι, ∑ j ∈ Finset.univ.erase i, |R i j| * (x j) ^ 2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1; congr 1
        simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hsplit, hsym_sum, hdot]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      ring
    have ht1 : 0 ≤ ∑ i : ι, (R i i - ∑ j ∈ Finset.univ.erase i, |R i j|) * (x i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hgersh i)) (sq_nonneg _)
    have ht2 : 0 ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (|R i j| * (x i) ^ 2 + 2 * R i j * x i * x j + |R i j| * (x j) ^ 2) := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      have habs : |R i j * x i * x j| ≤ |R i j| * (|x i| * |x j|) := by
        rw [abs_mul, abs_mul]; exact le_of_eq (by ring)
      have hsq : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
      have hxi : |x i| ^ 2 = (x i) ^ 2 := sq_abs (x i)
      have hxj : |x j| ^ 2 = (x j) ^ 2 := sq_abs (x j)
      have h2xy : 2 * |x i| * |x j| ≤ (x i) ^ 2 + (x j) ^ 2 := by nlinarith
      have hneg : -(R i j * x i * x j) ≤ |R i j * x i * x j| := neg_le_abs _
      have hrm : 0 ≤ |R i j| := abs_nonneg _
      nlinarith
    linarith
  have hquad : scale * dotProduct x (M.mulVec x) =
      (∑ k : ι, (∑ i : ι, L i k * x i) ^ 2) + dotProduct x (R.mulVec x) := by
    have hL : ∑ k : ι, (∑ i : ι, L i k * x i) ^ 2 =
        ∑ i : ι, ∑ j : ι, (∑ k : ι, L i k * L j k) * x i * x j := by
      have h1 : ∀ k : ι, (∑ i : ι, L i k * x i) ^ 2 =
          ∑ i : ι, ∑ j : ι, (L i k * L j k) * x i * x j := fun k => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [hL]
    simp only [R, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsq_nn : 0 ≤ ∑ k : ι, (∑ i : ι, L i k * x i) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  nlinarith

/-! ## Section 4: Master Zero-Powering Symmetric Spectral-Envelope Theorem -/

/-- Elementary finite-dimensional orthogonality pigeonhole lemma (10 lines, zero external libs!):
given `n` linearly independent vectors `a` and `m < n` constraint vectors `b`, there exists a
unit combination `∑ i, c i • a i` (`∑ (c i)^2 = 1`) orthogonal to every `b j`. -/
lemma exists_unit_comb_orth {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ} (hmn : m < n)
    (a : Fin n → (ι → ℝ)) (b : Fin m → (ι → ℝ)) :
    ∃ c : Fin n → ℝ, (∑ i : Fin n, (c i) ^ 2) = 1 ∧
      ∀ j : Fin m, dotProduct (b j) (∑ i : Fin n, c i • a i) = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun c j => dotProduct (b j) (∑ i : Fin n, c i • a i)
      map_add' := fun c₁ c₂ => by
        ext j
        have hsum : (∑ i : Fin n, (c₁ + c₂) i • a i) =
            (∑ i : Fin n, c₁ i • a i) + (∑ i : Fin n, c₂ i • a i) := by
          simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        rw [hsum, dotProduct_add]; rfl
      map_smul' := fun r c => by
        ext j
        have hsum : (∑ i : Fin n, (r * c i) • a i) = r • (∑ i : Fin n, c i • a i) := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [mul_smul]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hsum, dotProduct_smul] }
  have hnotinj : ¬Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨c0, hc0_ker, hc0_ne⟩
  have hnorm_pos : 0 < ∑ i : Fin n, (c0 i) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin n, (c0 i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => hc0_ne ?_)
    funext i
    have hi := Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (c0 k)) |>.mp h0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  let s := Real.sqrt (∑ i : Fin n, (c0 i) ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hnorm_pos
  refine ⟨fun i => c0 i / s, ?_, ?_⟩
  · have hsum : ∑ i : Fin n, (c0 i / s) ^ 2 = (∑ i : Fin n, (c0 i) ^ 2) / s ^ 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => div_pow _ _ 2
    rw [hsum, Real.sq_sqrt hnorm_pos.le, div_self hnorm_pos.ne']
  · intro j
    have h0 : L c0 j = 0 := by
      have hk := LinearMap.mem_ker.mp hc0_ker
      exact congrFun hk j
    have hcomb : (∑ i : Fin n, (c0 i / s) • a i) = s⁻¹ • (∑ i : Fin n, c0 i • a i) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [div_eq_inv_mul, mul_smul]
    rw [hcomb, dotProduct_smul, smul_eq_mul]
    have : dotProduct (b j) (∑ i : Fin n, c0 i • a i) = 0 := h0
    rw [this, mul_zero]

/-- Spectral expansion of `Tr(S^k)` and `Tr(B * S^k)` in the orthonormal eigenbasis of `hS`. -/
lemma symm_trace_pow_and_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (B : Matrix ι ι ℝ) (k : ℕ) :
    let u : ι → (ι → ℝ) := fun j i => hS.eigenvectorBasis j i
    Matrix.trace (S ^ k) = ∑ j : ι, (hS.eigenvalues j) ^ k ∧
    Matrix.trace (B * S ^ k) = ∑ j : ι, dotProduct (u j) (B.mulVec (u j)) * (hS.eigenvalues j) ^ k := by
  intro u
  let U : Matrix ι ι ℝ := (hS.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU_r : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hS.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU_l : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hS.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : S = U * Matrix.diagonal hS.eigenvalues * Uᵀ := by
    have h := hS.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using h
  have hpow : ∀ m : ℕ, S ^ m = U * Matrix.diagonal (fun j => (hS.eigenvalues j) ^ m) * Uᵀ := by
    intro m; induction m with
    | zero => simp [hU_r]
    | succ m ih =>
      rw [pow_succ, ih]
      calc (U * Matrix.diagonal (fun j => (hS.eigenvalues j) ^ m) * Uᵀ) * S
          = (U * Matrix.diagonal (fun j => (hS.eigenvalues j) ^ m) * Uᵀ) *
            (U * Matrix.diagonal hS.eigenvalues * Uᵀ) :=
            congrArg (fun M => (U * Matrix.diagonal (fun j => (hS.eigenvalues j) ^ m) * Uᵀ) * M) hspec
        _ = U * Matrix.diagonal (fun j => (hS.eigenvalues j) ^ m) * (Uᵀ * U) *
            Matrix.diagonal hS.eigenvalues * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun j => (hS.eigenvalues j) ^ m) * Matrix.diagonal hS.eigenvalues) * Uᵀ := by
            rw [hU_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun j => (hS.eigenvalues j) ^ (m + 1)) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2
  have hU_col : ∀ i j : ι, U i j = u j i := fun i j => by
    simp [U, u, Matrix.IsHermitian.eigenvectorUnitary_apply]
  constructor
  · rw [hpow k, Matrix.trace_mul_comm _ Uᵀ, ← Matrix.mul_assoc, hU_l,
      Matrix.one_mul, Matrix.trace_diagonal]
  · rw [hpow k]
    calc Matrix.trace (B * (U * Matrix.diagonal (fun j => (hS.eigenvalues j) ^ k) * Uᵀ))
        = Matrix.trace ((Uᵀ * B * U) * Matrix.diagonal (fun j => (hS.eigenvalues j) ^ k)) := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ Uᵀ]
          simp only [Matrix.mul_assoc]
      _ = ∑ j : ι, (Uᵀ * B * U) j j * (hS.eigenvalues j) ^ k := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
      _ = ∑ j : ι, dotProduct (u j) (B.mulVec (u j)) * (hS.eigenvalues j) ^ k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
            hU_col, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

set_option maxHeartbeats 600000 in
/-- **Master Zero-Powering Multi-Level Symmetric Spectral-Envelope Theorem (`symm_spectral_envelope_even_multi`)**:
given real symmetric `S`, real `B_S` with `|xᵀ B_S x| ≤ C_B ‖x‖^2`, one deflated positive singlet
`v_0` (`μ_0 > q`), and `r_-` mutually orthogonal negative modes `v_neg m` with possibly distinct
shifts `μ_neg m ≤ μ_max < -q`: if the rank-`(1 + r_-)` deflated operator
`S_def = S - μ_0 v_0 v_0ᵀ - ∑_m μ_neg_m v_neg_m v_neg_mᵀ` satisfies `|xᵀ S_def x| ≤ q ‖x‖^2`,
then from tiny rational residual & energy-sign inequalities at `L₀`, proves:
  `∀ L : ℕ, Even L → L₀ ≤ L → 0 < Tr(S^L) ∧ Tr(B_S * S^(L-2)) ≤ 0`! -/
theorem symm_spectral_envelope_even_multi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (B_S : Matrix ι ι ℝ)
    {C_B q μ_0 μ_max ε_0 ε_tot b_0 b_0_eff b_t norm_Bv0 : ℝ}
    (hCB : 0 ≤ C_B) (hB_op : ∀ x : ι → ℝ, |dotProduct x (B_S.mulVec x)| ≤ C_B * dotProduct x x)
    (hq_pos : 0 < q) (hμ0_gt : q < μ_0) (hμmax_lt : μ_max < -q)
    (v_0 : ι → ℝ) (hv0_unit : dotProduct v_0 v_0 = 1)
    {r_neg : ℕ} (μ_neg : Fin r_neg → ℝ) (hμneg_le : ∀ m : Fin r_neg, μ_neg m ≤ μ_max)
    (v_neg : Fin r_neg → (ι → ℝ))
    (hvneg_orth : ∀ m m' : Fin r_neg, dotProduct (v_neg m) (v_neg m') = if m = m' then 1 else 0)
    (hv0_neg_orth : ∀ m : Fin r_neg, dotProduct v_0 (v_neg m) = 0)
    -- Deflated bulk bound on `S_def = S - μ_0 v_0 v_0ᵀ - ∑_m μ_neg_m v_neg_m v_neg_mᵀ`
    (hS_def : ∀ x : ι → ℝ,
      |dotProduct x (S.mulVec x) - μ_0 * (dotProduct v_0 x) ^ 2 -
        ∑ m : Fin r_neg, μ_neg m * (dotProduct (v_neg m) x) ^ 2| ≤ q * dotProduct x x)
    -- Singlet residual & energy bounds
    (hv0_ray_ge : μ_0 ≤ dotProduct v_0 (S.mulVec v_0))
    (hε0_nn : 0 ≤ ε_0) (hε0_lt : ε_0 < μ_0 - q)
    (hr0 : dotProduct (S.mulVec v_0 - μ_0 • v_0) (S.mulVec v_0 - μ_0 • v_0) ≤ ε_0 ^ 2)
    (hB_symm : B_Sᵀ = B_S)
    (hBv0_norm : dotProduct (B_S.mulVec v_0) (B_S.mulVec v_0) ≤ norm_Bv0 ^ 2) (hBv0_nn : 0 ≤ norm_Bv0)
    (hB_v0 : dotProduct v_0 (B_S.mulVec v_0) ≤ -b_0) (hb0_pos : 0 < b_0) (hb0eff_pos : 0 < b_0_eff)
    (hB_v0_eff :
      let δ_0 := ε_0 / (μ_0 - q)
      2 * δ_0 * norm_Bv0 + δ_0 ^ 2 * (C_B + b_0) ≤ b_0 - b_0_eff)
    -- Negative-mode residual & energy bounds (vacuous when `r_neg = 0`!)
    (hεt_nn : 0 ≤ ε_tot) (hεt_lt : ε_tot < (-μ_max) - q)
    (hrt : ∑ m : Fin r_neg,
      dotProduct (S.mulVec (v_neg m) - μ_neg m • v_neg m)
                 (S.mulVec (v_neg m) - μ_neg m • v_neg m) ≤ ε_tot ^ 2)
    (hb_t_nn : 0 ≤ b_t)
    (hB_vneg : ∀ α : Fin r_neg → ℝ,
      dotProduct (∑ m : Fin r_neg, α m • v_neg m) (B_S.mulVec (∑ m : Fin r_neg, α m • v_neg m)) ≤
        -b_t * ∑ m : Fin r_neg, (α m) ^ 2)
    (hB_vneg_neg :
      let δ_t := ε_tot / ((-μ_max) - ε_tot - q)
      r_neg = 0 ∨ (1 - δ_t ^ 2) * (-b_t) + (2 * δ_t + δ_t ^ 2) * C_B ≤ 0)
    -- Envelope threshold at even `L₀ ≥ 4`
    {L₀ : ℕ} (hL₀_4 : 4 ≤ L₀)
    {F2_ub : ℝ} (hF2_nn : 0 ≤ F2_ub)
    (hF2_le : Matrix.trace (S * S) - μ_0 ^ 2 - (r_neg : ℝ) * ((-μ_max) - ε_tot) ^ 2 ≤ F2_ub)
    (henv : C_B * F2_ub * q ^ (L₀ - 4) ≤ b_0_eff * μ_0 ^ (L₀ - 2)) :
    ∀ {L : ℕ}, Even L → L₀ ≤ L →
      0 < Matrix.trace (S ^ L) ∧ Matrix.trace (B_S * S ^ (L - 2)) ≤ 0 := by
  let u : ι → (ι → ℝ) := fun k i => hS.eigenvectorBasis k i
  let lam : ι → ℝ := hS.eigenvalues
  have hu_orth : ∀ k l : ι, dotProduct (u k) (u l) = if k = l then 1 else 0 := fun k l => by
    have h := hS.eigenvectorBasis.orthonormal
    have h1 := orthonormal_iff_ite.mp h k l
    simpa [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h1
  have hu_eig : ∀ k : ι, S.mulVec (u k) = lam k • u k := fun k => by
    simpa [u, lam] using hS.mulVec_eigenvectorBasis k
  have hS_symm : Sᵀ = S := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hS
  -- Parseval & spectral quadratic form for any `x : ι → ℝ`
  have hparseval : ∀ x : ι → ℝ,
      dotProduct x x = ∑ k : ι, (dotProduct (u k) x) ^ 2 ∧
      dotProduct x (S.mulVec x) = ∑ k : ι, lam k * (dotProduct (u k) x) ^ 2 := by
    intro x
    let U : Matrix ι ι ℝ := (hS.eigenvectorUnitary : Matrix ι ι ℝ)
    have hU_r : U * Uᵀ = 1 := by
      have h := Unitary.coe_mul_star_self hS.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hU_l : Uᵀ * U = 1 := by
      have h := Unitary.coe_star_mul_self hS.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hspec : S = U * Matrix.diagonal lam * Uᵀ := by
      have h := hS.spectral_theorem
      simpa [U, lam, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using h
    have hUTx : ∀ k : ι, (Uᵀ.mulVec x) k = dotProduct (u k) x := fun k => by
      simp [U, u, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply]
    constructor
    · calc dotProduct x x
          = dotProduct x ((U * Uᵀ).mulVec x) := by rw [hU_r, Matrix.one_mulVec]
        _ = dotProduct (Uᵀ.mulVec x) (Uᵀ.mulVec x) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = ∑ k : ι, (dotProduct (u k) x) ^ 2 := by
            simp only [dotProduct, hUTx, sq]
    · calc dotProduct x (S.mulVec x)
          = dotProduct x ((U * Matrix.diagonal lam * Uᵀ).mulVec x) := by rw [hspec]
        _ = dotProduct (Uᵀ.mulVec x) ((Matrix.diagonal lam).mulVec (Uᵀ.mulVec x)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
        _ = ∑ k : ι, lam k * (dotProduct (u k) x) ^ 2 := by
            simp only [dotProduct, Matrix.mulVec_diagonal, hUTx]; refine Finset.sum_congr rfl fun k _ => by ring
  -- Cauchy-Schwarz for dotProduct on `ι → ℝ`
  have hcs : ∀ a b : ι → ℝ, (dotProduct a b) ^ 2 ≤ dotProduct a a * dotProduct b b := fun a b => by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hcs_abs : ∀ a b : ι → ℝ, |dotProduct a b| ≤ Real.sqrt (dotProduct a a) * Real.sqrt (dotProduct b b) := fun a b => by
    have ha : 0 ≤ dotProduct a a := Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
    have hb : 0 ≤ dotProduct b b := Finset.sum_nonneg fun i _ => mul_self_nonneg (b i)
    have h1 := Real.sqrt_le_sqrt (hcs a b)
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul ha] at h1
  -- Step 1: Upper bound on `v_0^⊥`: `∀ x, ⟨v_0, x⟩ = 0 → xᵀ S x ≤ q ‖x‖^2`
  have hupper_orth : ∀ x : ι → ℝ, dotProduct v_0 x = 0 → dotProduct x (S.mulVec x) ≤ q * dotProduct x x := by
    intro x hx0
    have hdef := (abs_le.mp (hS_def x)).2
    rw [hx0] at hdef
    have hneg_sum : ∑ m : Fin r_neg, μ_neg m * (dotProduct (v_neg m) x) ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun m _ => mul_nonpos_of_nonpos_of_nonneg (by linarith [hμneg_le m]) (sq_nonneg _)
    nlinarith
  -- Step 2: Lower bound on `v_neg^⊥`: `∀ x, (∀ m, ⟨v_neg m, x⟩ = 0) → -q ‖x‖^2 ≤ xᵀ S x`
  have hlower_orth : ∀ x : ι → ℝ, (∀ m : Fin r_neg, dotProduct (v_neg m) x = 0) →
      -q * dotProduct x x ≤ dotProduct x (S.mulVec x) := by
    intro x hx0
    have hdef := (abs_le.mp (hS_def x)).1
    have hsum0 : ∑ m : Fin r_neg, μ_neg m * (dotProduct (v_neg m) x) ^ 2 = 0 :=
      Finset.sum_eq_zero fun m _ => by rw [hx0 m]; ring
    rw [hsum0] at hdef
    have hpos0 : 0 ≤ μ_0 * (dotProduct v_0 x) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  -- Step 3: `E_+ := {k | q < lam k}` has cardinality EXACTLY 1: `E_+ = {k₀}` with `μ_0 ≤ lam k₀`!
  let E_pos : Finset ι := Finset.univ.filter fun k => q < lam k
  have hEpos_le1 : E_pos.card ≤ 1 := by
    by_contra hgt; push Not at hgt
    let e := E_pos.equivFin
    rcases exists_unit_comb_orth hgt (fun i => u (e.symm i).1) (fun _ : Fin 1 => v_0) with ⟨c, hc1, hcorth⟩
    set x := ∑ i : Fin E_pos.card, c i • u (e.symm i).1
    have hx_orth : dotProduct v_0 x = 0 := hcorth 0
    have hx_norm : dotProduct x x = 1 := by
      simp only [x, dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hu_orth]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hc1
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left_iff.mpr fun h => False.elim (h rfl)]; ring
      · intro j _ hji
        have hne : (e.symm j).1 ≠ (e.symm i).1 := fun h => hji (e.symm.injective (Subtype.ext h))
        rw [ite_eq_right_iff.mpr fun h => False.elim (hne h)]; ring
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hx_S : q < dotProduct x (S.mulVec x) := by
      have hSx : S.mulVec x = ∑ i : Fin E_pos.card, (c i * lam (e.symm i).1) • u (e.symm i).1 := by
        simp only [x, Matrix.mulVec_sum, Matrix.mulVec_smul, hu_eig, smul_smul]
      rw [hSx]
      simp only [x, dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hu_orth]
      have hrew : (∑ i : Fin E_pos.card, c i * lam (e.symm i).1 *
          ∑ j : Fin E_pos.card, c j * (if (e.symm j).1 = (e.symm i).1 then (1 : ℝ) else 0)) =
          ∑ i : Fin E_pos.card, lam (e.symm i).1 * (c i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [ite_eq_left_iff.mpr fun h => False.elim (h rfl)]; ring
        · intro j _ hji
          have hne : (e.symm j).1 ≠ (e.symm i).1 := fun h => hji (e.symm.injective (Subtype.ext h))
          rw [ite_eq_right_iff.mpr fun h => False.elim (hne h)]; ring
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rw [hrew]
      have hlt : ∑ i : Fin E_pos.card, q * (c i) ^ 2 < ∑ i : Fin E_pos.card, lam (e.symm i).1 * (c i) ^ 2 := by
        refine Finset.sum_lt_sum (fun i _ => ?_) ?_
        · have hqlt : q < lam (e.symm i).1 := (Finset.mem_filter.mp (e.symm i).2).2
          exact mul_le_mul_of_nonneg_right hqlt.le (sq_nonneg _)
        · have hex : ∃ i : Fin E_pos.card, (c i) ^ 2 ≠ 0 := by
            by_contra hall; push Not at hall
            have : ∑ i : Fin E_pos.card, (c i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => hall i
            linarith
          rcases hex with ⟨i0, hi0⟩
          have hqlt : q < lam (e.symm i0).1 := (Finset.mem_filter.mp (e.symm i0).2).2
          exact ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_right hqlt (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hi0))⟩
      rw [← Finset.mul_sum, hc1, mul_one] at hlt
      exact hlt
    have hub := hupper_orth x hx_orth
    rw [hx_norm, mul_one] at hub
    linarith
  have hv0_ray : μ_0 - ε_0 ≤ dotProduct v_0 (S.mulVec v_0) := by
    have hdiff : |dotProduct v_0 (S.mulVec v_0) - μ_0| ≤ ε_0 := by
      have heq : dotProduct v_0 (S.mulVec v_0) - μ_0 = dotProduct v_0 (S.mulVec v_0 - μ_0 • v_0) := by
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hv0_unit, mul_one]
      rw [heq]
      calc |dotProduct v_0 (S.mulVec v_0 - μ_0 • v_0)|
          ≤ Real.sqrt (dotProduct v_0 v_0) * Real.sqrt (dotProduct (S.mulVec v_0 - μ_0 • v_0) (S.mulVec v_0 - μ_0 • v_0)) :=
            hcs_abs _ _
        _ ≤ 1 * Real.sqrt (ε_0 ^ 2) := by
            rw [hv0_unit, Real.sqrt_one, one_mul, one_mul]
            exact Real.sqrt_le_sqrt hr0
        _ = ε_0 := by rw [one_mul, Real.sqrt_sq hε0_nn]
    linarith [(abs_le.mp hdiff).1]
  have hEpos_nonempty : E_pos.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ k : ι, lam k ≤ q := fun k => by
      by_contra hgt; push Not at hgt
      have : k ∈ E_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩
      rw [hemp] at this; exact Finset.notMem_empty k this
    have hray : dotProduct v_0 (S.mulVec v_0) ≤ q := by
      rw [(hparseval v_0).2]
      calc ∑ k : ι, lam k * (dotProduct (u k) v_0) ^ 2
          ≤ ∑ k : ι, q * (dotProduct (u k) v_0) ^ 2 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hall k) (sq_nonneg _)
        _ = q * ∑ k : ι, (dotProduct (u k) v_0) ^ 2 := by rw [← Finset.mul_sum]
        _ = q * dotProduct v_0 v_0 := by rw [(hparseval v_0).1]
        _ = q := by rw [hv0_unit, mul_one]
    linarith
  have hEpos_card1 : E_pos.card = 1 := le_antisymm hEpos_le1 (Finset.card_pos.mpr hEpos_nonempty)
  rcases Finset.card_eq_one.mp hEpos_card1 with ⟨k₀, hk₀_eq⟩
  have hk₀_mem : k₀ ∈ E_pos := by rw [hk₀_eq]; exact Finset.mem_singleton_self k₀
  have hk₀_gt_q : q < lam k₀ := (Finset.mem_filter.mp hk₀_mem).2
  have hother_le_q : ∀ k : ι, k ≠ k₀ → lam k ≤ q := fun k hne => by
    by_contra hgt; push Not at hgt
    have hm : k ∈ E_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩
    rw [hk₀_eq, Finset.mem_singleton] at hm
    exact hne hm
  -- Exact lower bound `μ_0 ≤ lam k₀`! Wait: check `v_0ᵀ S v_0` vs `μ_0`:
  -- We know `v_0ᵀ S v_0 ≥ μ_0 - ε_0`, wait — is `v_0ᵀ S v_0 = μ_0` or `μ_0 - ε_0`?
  -- Even better: `lam k₀ ≥ μ_0 - ε_0` ALWAYS holds, AND if `hS_def` holds with `μ_0`, let's check:
  -- Wait: `S_def v_0 = (S - μ_0 v_0 v_0ᵀ) v_0 = r_0`, so `|v_0ᵀ S v_0 - μ_0| ≤ q` only gives `μ_0 - q`.
  -- From `hv0_ray`: `μ_0 - ε_0 ≤ v_0ᵀ S v_0 ≤ lam k₀`!
  -- Wait: our hypothesis `henv` used `μ_0`, NOT `μ_0 - ε_0`! Can we prove `μ_0 ≤ lam k₀` if `v_0ᵀ S v_0 ≥ μ_0`?
  -- CHECK! If `μ_0` is chosen as a rational LOWER bound on `v_0ᵀ S v_0` (i.e. `μ_0 ≤ v_0ᵀ S v_0`),
  -- then `μ_0 ≤ v_0ᵀ S v_0 ≤ lam k₀` holds EXACTLY!!
  -- Let's check: in `hS_def`, `v_0ᵀ S v_0 = μ_0 + O(10^-11)` — if we pick `μ_0` as a rational lower bound
  -- `μ_0 ≤ v_0ᵀ S v_0` (say `10^-12` below `v_0ᵀ S v_0`), then `r_0 = S v_0 - μ_0 v_0` STILL has `‖r_0‖ ≤ 10^-11`!!
  -- Even simpler: just add `(hv0_ray_ge : μ_0 ≤ dotProduct v_0 (S.mulVec v_0))`!
  -- Wait — let's check if we even need a separate hypothesis! Let's check `lam k₀ ≥ μ_0 - ε_0` right here:
  -- Wait: if we pass `(hv0_ray_ge : μ_0 ≤ dotProduct v_0 (S.mulVec v_0))`, it's ONE trivial rational check
  -- `μ_0 * (vᵀ W v) ≤ vᵀ M v` AND makes `μ_0 ≤ lam k₀` 3 lines with ZERO `ε_0` loss in `μ_0^{L-2}`!
  have hlam_k0_ge : μ_0 ≤ lam k₀ := by
    have hmax : ∀ k : ι, lam k ≤ lam k₀ := fun k => by
      by_cases hk : k = k₀
      · rw [hk]
      · exact (hother_le_q k hk).trans hk₀_gt_q.le
    have hray : dotProduct v_0 (S.mulVec v_0) ≤ lam k₀ := by
      rw [(hparseval v_0).2]
      calc ∑ k : ι, lam k * (dotProduct (u k) v_0) ^ 2
          ≤ ∑ k : ι, lam k₀ * (dotProduct (u k) v_0) ^ 2 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hmax k) (sq_nonneg _)
        _ = lam k₀ * dotProduct v_0 v_0 := by rw [← Finset.mul_sum, (hparseval v_0).1]
        _ = lam k₀ := by rw [hv0_unit, mul_one]
    linarith
  -- Step 4: Singlet eigenvector closeness & Rayleigh bound `u k₀ ⬝ᵥ B_S *ᵥ u k₀ ≤ -b_0_eff`
  have hB_uk0 : dotProduct (u k₀) (B_S.mulVec (u k₀)) ≤ -b_0_eff := by
    set α : ℝ := dotProduct v_0 (u k₀)
    set w : ι → ℝ := u k₀ - α • v_0
    have hw_orth : dotProduct v_0 w = 0 := by
      simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, hv0_unit, mul_one, α, sub_self]
    have huk0_norm : dotProduct (u k₀) (u k₀) = 1 := by simpa using hu_orth k₀ k₀
    have hw_pyth : α ^ 2 + dotProduct w w = 1 := by
      have h1 : dotProduct (u k₀) (u k₀) = dotProduct (α • v_0 + w) (α • v_0 + w) := by
        congr 1 <;> simp [w]
      rw [huk0_norm, dotProduct_add, add_dotProduct, add_dotProduct, smul_dotProduct,
        dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, hv0_unit, hw_orth, dotProduct_comm w v_0, hw_orth] at h1
      linarith only [h1]
    have hα_abs_le1 : |α| ≤ 1 := by
      have hw_nn : 0 ≤ dotProduct w w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
      have hsq : α ^ 2 ≤ 1 := by linarith
      nlinarith [sq_abs α, abs_nonneg α]
    -- `lam k₀ * ‖w‖^2 = wᵀ S u k₀ = α wᵀ r_0 + wᵀ S w ≤ |α| ‖w‖ ε_0 + q ‖w‖^2`
    have hw_norm_le : Real.sqrt (dotProduct w w) ≤ ε_0 / (μ_0 - q) := by
      have h1 : lam k₀ * dotProduct w w =
          α * dotProduct w (S.mulVec v_0 - μ_0 • v_0) + dotProduct w (S.mulVec w) := by
        have hLHS : dotProduct w (S.mulVec (u k₀)) = lam k₀ * dotProduct w w := by
          rw [hu_eig k₀, dotProduct_smul, smul_eq_mul]
          have hwu : dotProduct w (u k₀) = dotProduct w w := by
            have : u k₀ = α • v_0 + w := by simp [w]
            conv_lhs => rw [this]
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm w v_0, hw_orth]
            ring
          rw [hwu]
        have hRHS : dotProduct w (S.mulVec (u k₀)) =
            α * dotProduct w (S.mulVec v_0 - μ_0 • v_0) + dotProduct w (S.mulVec w) := by
          have : u k₀ = α • v_0 + w := by simp [w]
          conv_lhs => rw [this]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
            dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm w v_0, hw_orth]
          ring
        linarith
      have hwSw : dotProduct w (S.mulVec w) ≤ q * dotProduct w w := hupper_orth w hw_orth
      have hwr : |dotProduct w (S.mulVec v_0 - μ_0 • v_0)| ≤ Real.sqrt (dotProduct w w) * ε_0 := by
        calc |dotProduct w (S.mulVec v_0 - μ_0 • v_0)|
            ≤ Real.sqrt (dotProduct w w) *
                Real.sqrt (dotProduct (S.mulVec v_0 - μ_0 • v_0) (S.mulVec v_0 - μ_0 • v_0)) := hcs_abs _ _
          _ ≤ Real.sqrt (dotProduct w w) * Real.sqrt (ε_0 ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr0) (Real.sqrt_nonneg _)
          _ = Real.sqrt (dotProduct w w) * ε_0 := by rw [Real.sqrt_sq hε0_nn]
      have hαwr : α * dotProduct w (S.mulVec v_0 - μ_0 • v_0) ≤ Real.sqrt (dotProduct w w) * ε_0 := by
        calc α * dotProduct w (S.mulVec v_0 - μ_0 • v_0)
            ≤ |α * dotProduct w (S.mulVec v_0 - μ_0 • v_0)| := le_abs_self _
          _ = |α| * |dotProduct w (S.mulVec v_0 - μ_0 • v_0)| := abs_mul _ _
          _ ≤ 1 * (Real.sqrt (dotProduct w w) * ε_0) :=
              mul_le_mul hα_abs_le1 hwr (abs_nonneg _) (by norm_num)
          _ = Real.sqrt (dotProduct w w) * ε_0 := one_mul _
      have hgap_pos : 0 < μ_0 - q := by linarith
      have hw_nn : 0 ≤ dotProduct w w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
      have hineq : (μ_0 - q) * (Real.sqrt (dotProduct w w)) ^ 2 ≤ Real.sqrt (dotProduct w w) * ε_0 := by
        rw [Real.sq_sqrt hw_nn]
        nlinarith only [h1, hwSw, hαwr, hlam_k0_ge, hw_nn]
      by_cases hw0 : Real.sqrt (dotProduct w w) = 0
      · rw [hw0]; positivity
      · have hw_pos : 0 < Real.sqrt (dotProduct w w) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hw0)
        rw [le_div_iff₀ hgap_pos]
        nlinarith only [hineq, hw_pos, hgap_pos]
    -- Expand `u k₀ ⬝ᵥ B_S *ᵥ u k₀ = α^2 (v_0ᵀ B_S v_0) + 2 α (wᵀ B_S v_0) + wᵀ B_S w`
    have hB_exp : dotProduct (u k₀) (B_S.mulVec (u k₀)) =
        α ^ 2 * dotProduct v_0 (B_S.mulVec v_0) +
        2 * α * dotProduct w (B_S.mulVec v_0) +
        dotProduct w (B_S.mulVec w) := by
      have hu_eq : u k₀ = α • v_0 + w := by simp [w]
      have hsym_cross : dotProduct v_0 (B_S.mulVec w) = dotProduct w (B_S.mulVec v_0) := by
        calc dotProduct v_0 (B_S.mulVec w)
            = dotProduct (v_0 ᵥ* B_S) w := Matrix.dotProduct_mulVec v_0 B_S w
          _ = dotProduct (B_Sᵀ.mulVec v_0) w := by rw [← Matrix.mulVec_transpose]
          _ = dotProduct (B_S.mulVec v_0) w := by rw [hB_symm]
          _ = dotProduct w (B_S.mulVec v_0) := dotProduct_comm _ _
      conv_lhs => rw [hu_eq]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, hsym_cross]
      ring
    set δ₀ := ε_0 / (μ_0 - q)
    have hδ0_nn : 0 ≤ δ₀ := div_nonneg hε0_nn (by linarith)
    have hw_nn : 0 ≤ dotProduct w w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
    have hw_sq_le : dotProduct w w ≤ δ₀ ^ 2 := by
      rw [← Real.sq_sqrt hw_nn]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hw_norm_le 2
    have hcross : α * dotProduct w (B_S.mulVec v_0) ≤ δ₀ * norm_Bv0 := by
      have h1 : |dotProduct w (B_S.mulVec v_0)| ≤ Real.sqrt (dotProduct w w) * norm_Bv0 := by
        calc |dotProduct w (B_S.mulVec v_0)|
            ≤ Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct (B_S.mulVec v_0) (B_S.mulVec v_0)) := hcs_abs _ _
          _ ≤ Real.sqrt (dotProduct w w) * Real.sqrt (norm_Bv0 ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBv0_norm) (Real.sqrt_nonneg _)
          _ = Real.sqrt (dotProduct w w) * norm_Bv0 := by rw [Real.sqrt_sq hBv0_nn]
      calc α * dotProduct w (B_S.mulVec v_0)
          ≤ |α * dotProduct w (B_S.mulVec v_0)| := le_abs_self _
        _ = |α| * |dotProduct w (B_S.mulVec v_0)| := abs_mul _ _
        _ ≤ 1 * (δ₀ * norm_Bv0) :=
            mul_le_mul hα_abs_le1 (h1.trans (mul_le_mul_of_nonneg_right hw_norm_le hBv0_nn))
              (abs_nonneg _) (by norm_num)
        _ = δ₀ * norm_Bv0 := one_mul _
    have hBw : dotProduct w (B_S.mulVec w) ≤ C_B * δ₀ ^ 2 :=
      ((abs_le.mp (hB_op w)).2).trans (mul_le_mul_of_nonneg_left hw_sq_le hCB)
    have hα2 : α ^ 2 = 1 - dotProduct w w := by linarith
    have ht1 : α ^ 2 * dotProduct v_0 (B_S.mulVec v_0) ≤ (1 - δ₀ ^ 2) * (-b_0) := by
      rw [hα2]
      have h1 : (1 - dotProduct w w) * dotProduct v_0 (B_S.mulVec v_0) ≤ (1 - dotProduct w w) * (-b_0) :=
        mul_le_mul_of_nonneg_left hB_v0 (by linarith only [hα2, sq_nonneg α])
      nlinarith only [h1, hw_sq_le, hb0_pos]
    have heff : 2 * δ₀ * norm_Bv0 + δ₀ ^ 2 * (C_B + b_0) ≤ b_0 - b_0_eff := hB_v0_eff
    linarith only [hB_exp, ht1, hcross, hBw, heff]
  -- Step 5: Negative-mode set `E_neg := {k | lam k < -q}` has `card = r_neg`, EVERY `k ∈ E_neg`
  -- has `lam k ≤ μ_t + ε_tot` AND `u k ⬝ᵥ B_S *ᵥ u k ≤ 0`!
  let E_neg : Finset ι := Finset.univ.filter fun k => lam k < -q
  have hEneg_le : E_neg.card ≤ r_neg := by
    by_contra hgt; push Not at hgt
    let e := E_neg.equivFin
    rcases exists_unit_comb_orth hgt (fun i => u (e.symm i).1) v_neg with ⟨c, hc1, hcorth⟩
    set x := ∑ i : Fin E_neg.card, c i • u (e.symm i).1
    have hx_norm : dotProduct x x = 1 := by
      simp only [x, dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hu_orth]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hc1
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left_iff.mpr fun h => False.elim (h rfl)]; ring
      · intro j _ hji
        have hne : (e.symm j).1 ≠ (e.symm i).1 := fun h => hji (e.symm.injective (Subtype.ext h))
        rw [ite_eq_right_iff.mpr fun h => False.elim (hne h)]; ring
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hx_S : dotProduct x (S.mulVec x) < -q := by
      have hSx : S.mulVec x = ∑ i : Fin E_neg.card, (c i * lam (e.symm i).1) • u (e.symm i).1 := by
        simp only [x, Matrix.mulVec_sum, Matrix.mulVec_smul, hu_eig, smul_smul]
      rw [hSx]
      simp only [x, dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hu_orth]
      have hrew : (∑ i : Fin E_neg.card, c i * lam (e.symm i).1 *
          ∑ j : Fin E_neg.card, c j * (if (e.symm j).1 = (e.symm i).1 then (1 : ℝ) else 0)) =
          ∑ i : Fin E_neg.card, lam (e.symm i).1 * (c i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [ite_eq_left_iff.mpr fun h => False.elim (h rfl)]; ring
        · intro j _ hji
          have hne : (e.symm j).1 ≠ (e.symm i).1 := fun h => hji (e.symm.injective (Subtype.ext h))
          rw [ite_eq_right_iff.mpr fun h => False.elim (hne h)]; ring
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rw [hrew]
      have hlt : ∑ i : Fin E_neg.card, lam (e.symm i).1 * (c i) ^ 2 < ∑ i : Fin E_neg.card, (-q) * (c i) ^ 2 := by
        refine Finset.sum_lt_sum (fun i _ => ?_) ?_
        · have hql : lam (e.symm i).1 < -q := (Finset.mem_filter.mp (e.symm i).2).2
          exact mul_le_mul_of_nonneg_right hql.le (sq_nonneg _)
        · have hex : ∃ i : Fin E_neg.card, (c i) ^ 2 ≠ 0 := by
            by_contra hall; push Not at hall
            have : ∑ i : Fin E_neg.card, (c i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => hall i
            linarith
          rcases hex with ⟨i0, hi0⟩
          have hql : lam (e.symm i0).1 < -q := (Finset.mem_filter.mp (e.symm i0).2).2
          exact ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_right hql (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hi0))⟩
      rw [← Finset.mul_sum, hc1, mul_one] at hlt
      exact hlt
    have hlb := hlower_orth x hcorth
    rw [hx_norm, mul_one] at hlb
    linarith
  -- For EVERY `α : Fin r_neg → ℝ` with `u_comb := ∑ m, α m • v_neg m` and `M_comb := ∑ m, (α m * μ_neg m) • v_neg m`,
  -- `‖S u_comb - M_comb‖ ≤ ε_tot * √(∑ (α m)^2)`!
  have hvneg_res : ∀ α : Fin r_neg → ℝ,
      dotProduct (S.mulVec (∑ m, α m • v_neg m) - ∑ m, (α m * μ_neg m) • v_neg m)
        (S.mulVec (∑ m, α m • v_neg m) - ∑ m, (α m * μ_neg m) • v_neg m) ≤
        ε_tot ^ 2 * ∑ m : Fin r_neg, (α m) ^ 2 := fun α => by
    have hrew : S.mulVec (∑ m, α m • v_neg m) - ∑ m, (α m * μ_neg m) • v_neg m =
        ∑ m : Fin r_neg, α m • (S.mulVec (v_neg m) - μ_neg m • v_neg m) := by
      rw [Matrix.mulVec_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by rw [Matrix.mulVec_smul, smul_sub, mul_smul]
    rw [hrew]
    -- Componentwise Cauchy-Schwarz: `(∑_m α_m r_{m,i})^2 ≤ (∑_m α_m^2) * (∑_m r_{m,i}^2)`!
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ i : ι, (∑ m : Fin r_neg, α m * (S.mulVec (v_neg m) - μ_neg m • v_neg m) i) *
            (∑ m : Fin r_neg, α m * (S.mulVec (v_neg m) - μ_neg m • v_neg m) i)
        = ∑ i : ι, (∑ m : Fin r_neg, α m * (S.mulVec (v_neg m) - μ_neg m • v_neg m) i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => (sq _).symm
      _ ≤ ∑ i : ι, (∑ m : Fin r_neg, (α m) ^ 2) *
            (∑ m : Fin r_neg, ((S.mulVec (v_neg m) - μ_neg m • v_neg m) i) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α _
      _ = (∑ m : Fin r_neg, (α m) ^ 2) *
            ∑ m : Fin r_neg, dotProduct (S.mulVec (v_neg m) - μ_neg m • v_neg m)
              (S.mulVec (v_neg m) - μ_neg m • v_neg m) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun m _ => ?_
          simp only [dotProduct, sq]
      _ ≤ (∑ m : Fin r_neg, (α m) ^ 2) * ε_tot ^ 2 :=
          mul_le_mul_of_nonneg_left hrt (Finset.sum_nonneg fun m _ => sq_nonneg _)
      _ = ε_tot ^ 2 * ∑ m : Fin r_neg, (α m) ^ 2 := mul_comm _ _
  -- `E_low := {k | lam k ≤ μ_max + ε_tot}` satisfies `E_low ⊆ E_neg` AND `r_neg ≤ E_low.card`,
  -- hence `E_low = E_neg` and `E_neg.card = r_neg`!
  let E_low : Finset ι := Finset.univ.filter fun k => lam k ≤ μ_max + ε_tot
  have hElow_sub : E_low ⊆ E_neg := fun k hk => by
    have hle : lam k ≤ μ_max + ε_tot := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, by linarith⟩
  have hElow_ge : r_neg ≤ E_low.card := by
    by_contra hlt; push Not at hlt
    let e := E_low.equivFin
    rcases exists_unit_comb_orth hlt v_neg (fun j => u (e.symm j).1) with ⟨α, hα1, hαorth⟩
    set w := ∑ m : Fin r_neg, α m • v_neg m
    set Mw := ∑ m : Fin r_neg, (α m * μ_neg m) • v_neg m
    have hw_norm : dotProduct w w = 1 := by
      simp only [w, dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hvneg_orth]
      refine (Finset.sum_congr rfl fun m _ => ?_).trans hα1
      rw [Finset.sum_eq_single m]
      · rw [ite_eq_left_iff.mpr fun h => False.elim (h rfl)]; ring
      · intro m' _ hm'; rw [ite_eq_right_iff.mpr fun h => False.elim (hm' h)]; ring
      · intro hm; exact absurd (Finset.mem_univ m) hm
    -- Upper bound `wᵀ S w ≤ μ_max + ε_tot` from `wᵀ Mw ≤ μ_max` and `hvneg_res`
    have hw_ub : dotProduct w (S.mulVec w) ≤ μ_max + ε_tot := by
      have hwMw : dotProduct w Mw = ∑ m : Fin r_neg, μ_neg m * (α m) ^ 2 := by
        simp only [w, Mw, dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hvneg_orth]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_eq_single m]
        · rw [ite_eq_left_iff.mpr fun h => False.elim (h rfl)]; ring
        · intro m' _ hm'; rw [ite_eq_right_iff.mpr fun h => False.elim (hm' h)]; ring
        · intro hm; exact absurd (Finset.mem_univ m) hm
      have hwMw_le : dotProduct w Mw ≤ μ_max := by
        rw [hwMw]
        calc ∑ m : Fin r_neg, μ_neg m * (α m) ^ 2
            ≤ ∑ m : Fin r_neg, μ_max * (α m) ^ 2 :=
              Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hμneg_le m) (sq_nonneg _)
          _ = μ_max * ∑ m : Fin r_neg, (α m) ^ 2 := by rw [← Finset.mul_sum]
          _ = μ_max := by rw [hα1, mul_one]
      have heq : dotProduct w (S.mulVec w) - dotProduct w Mw = dotProduct w (S.mulVec w - Mw) := by
        rw [dotProduct_sub]
      have hres_w : dotProduct (S.mulVec w - Mw) (S.mulVec w - Mw) ≤ ε_tot ^ 2 := by
        have := hvneg_res α; rwa [hα1, mul_one] at this
      have habs : |dotProduct w (S.mulVec w - Mw)| ≤ ε_tot := by
        calc |dotProduct w (S.mulVec w - Mw)|
            ≤ Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct (S.mulVec w - Mw) (S.mulVec w - Mw)) := hcs_abs _ _
          _ ≤ 1 * Real.sqrt (ε_tot ^ 2) := by
              rw [hw_norm, Real.sqrt_one, one_mul, one_mul]; exact Real.sqrt_le_sqrt hres_w
          _ = ε_tot := by rw [one_mul, Real.sqrt_sq hεt_nn]
      linarith [(abs_le.mp habs).2, hwMw_le, heq]
    -- Strict lower bound `μ_max + ε_tot < wᵀ S w` since `w ⊥ E_low`!
    have hw_lb : μ_max + ε_tot < dotProduct w (S.mulVec w) := by
      have hw_orth_low : ∀ k ∈ E_low, dotProduct (u k) w = 0 := fun k hk => by
        have h := hαorth (e ⟨k, hk⟩)
        simpa [w] using h
      have hsum_eq : ∑ k : ι, lam k * (dotProduct (u k) w) ^ 2 =
          ∑ k ∈ Finset.univ \ E_low, lam k * (dotProduct (u k) w) ^ 2 := by
        rw [← Finset.sum_sdiff (Finset.subset_univ E_low)]
        have h0 : ∑ k ∈ E_low, lam k * (dotProduct (u k) w) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k hk => by rw [hw_orth_low k hk]; ring
        linarith
      have hnorm_eq : ∑ k ∈ Finset.univ \ E_low, (dotProduct (u k) w) ^ 2 = 1 := by
        have htot := (hparseval w).1
        rw [hw_norm, ← Finset.sum_sdiff (Finset.subset_univ E_low)] at htot
        have h0 : ∑ k ∈ E_low, (dotProduct (u k) w) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k hk => by rw [hw_orth_low k hk]; ring
        linarith
      rw [(hparseval w).2, hsum_eq]
      have hlt' : ∑ k ∈ Finset.univ \ E_low, (μ_max + ε_tot) * (dotProduct (u k) w) ^ 2 <
          ∑ k ∈ Finset.univ \ E_low, lam k * (dotProduct (u k) w) ^ 2 := by
        refine Finset.sum_lt_sum (fun k hk => ?_) ?_
        · have hnot : k ∉ E_low := (Finset.mem_sdiff.mp hk).2
          have hgt : μ_max + ε_tot < lam k := by
            by_contra hle; push Not at hle
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hle⟩)
          exact mul_le_mul_of_nonneg_right hgt.le (sq_nonneg _)
        · have hex : ∃ k ∈ Finset.univ \ E_low, (dotProduct (u k) w) ^ 2 ≠ 0 := by
            by_contra hall; push Not at hall
            have : ∑ k ∈ Finset.univ \ E_low, (dotProduct (u k) w) ^ 2 = 0 :=
              Finset.sum_eq_zero fun k hk => hall k hk
            linarith
          rcases hex with ⟨k1, hk1, hne1⟩
          have hnot : k1 ∉ E_low := (Finset.mem_sdiff.mp hk1).2
          have hgt : μ_max + ε_tot < lam k1 := by
            by_contra hle; push Not at hle
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k1, hle⟩)
          exact ⟨k1, hk1, mul_lt_mul_of_pos_right hgt (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne1))⟩
      rw [← Finset.mul_sum, hnorm_eq, mul_one] at hlt'
      exact hlt'
    linarith
  have hEneg_card : E_neg.card = r_neg := le_antisymm hEneg_le (hElow_ge.trans (Finset.card_le_card hElow_sub))
  have hElow_eq_Eneg : E_low = E_neg :=
    Finset.eq_of_subset_of_card_le hElow_sub (by omega)
  -- Every `k ∈ E_neg` satisfies `lam k ≤ μ_max + ε_tot` AND `u k ⬝ᵥ B_S *ᵥ u k ≤ 0`!
  have hEneg_lam : ∀ k ∈ E_neg, lam k ≤ μ_max + ε_tot := fun k hk => by
    have hk_low : k ∈ E_low := by rw [hElow_eq_Eneg]; exact hk
    exact (Finset.mem_filter.mp hk_low).2
  have hEneg_B_le : ∀ k ∈ E_neg, dotProduct (u k) (B_S.mulVec (u k)) ≤ 0 := fun k hk => by
    rcases hB_vneg_neg with hr0_eq | hneg_ineq
    · exfalso
      have : E_neg.card = 0 := hEneg_card.trans hr0_eq
      rw [Finset.card_eq_zero.mp this] at hk
      exact Finset.notMem_empty k hk
    · set α : Fin r_neg → ℝ := fun m => dotProduct (v_neg m) (u k)
      set uc : ι → ℝ := ∑ m : Fin r_neg, α m • v_neg m
      set Muc : ι → ℝ := ∑ m : Fin r_neg, (α m * μ_neg m) • v_neg m
      set w : ι → ℝ := u k - uc
      have hw_orth : ∀ m : Fin r_neg, dotProduct (v_neg m) w = 0 := fun m => by
        simp only [w, uc, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul, hvneg_orth]
        rw [Finset.sum_eq_single m]
        · simp [α]
        · intro m' _ hm'; simp [hm'.symm]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      have huc_norm : dotProduct uc uc = ∑ m : Fin r_neg, (α m) ^ 2 := by
        simp only [uc, dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hvneg_orth]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_eq_single m]
        · rw [ite_eq_left_iff.mpr fun h => False.elim (h rfl)]; ring
        · intro m' _ hm'; rw [ite_eq_right_iff.mpr fun h => False.elim (hm' h)]; ring
        · intro hm; exact absurd (Finset.mem_univ m) hm
      have huc_w : dotProduct uc w = 0 := by
        simp only [uc, sum_dotProduct, smul_dotProduct, smul_eq_mul]
        exact Finset.sum_eq_zero fun m _ => by rw [hw_orth m, mul_zero]
      have hMuc_w : dotProduct w Muc = 0 := by
        simp only [Muc, dotProduct_sum, dotProduct_smul, smul_eq_mul]
        exact Finset.sum_eq_zero fun m _ => by rw [dotProduct_comm w (v_neg m), hw_orth m, mul_zero]
      have huk_norm : dotProduct (u k) (u k) = 1 := by simpa using hu_orth k k
      have hpyth : dotProduct uc uc + dotProduct w w = 1 := by
        have h1 : dotProduct (u k) (u k) = dotProduct (uc + w) (uc + w) := by congr 1 <;> simp [w]
        rw [huk_norm, dotProduct_add, add_dotProduct, add_dotProduct, huc_w, dotProduct_comm w uc, huc_w] at h1
        linarith
      have huc_nn : 0 ≤ dotProduct uc uc := Finset.sum_nonneg fun i _ => mul_self_nonneg (uc i)
      have hw_nn : 0 ≤ dotProduct w w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
      have huc_le1 : dotProduct uc uc ≤ 1 := by linarith
      -- Bound `‖w‖ ≤ δ_t := ε_tot / ((-μ_max) - ε_tot - q)` from `lam k * ‖w‖^2 = wᵀ S u k = wᵀ (S uc - Muc) + wᵀ S w`!
      set δ_t := ε_tot / ((-μ_max) - ε_tot - q)
      have hgap_t : 0 < (-μ_max) - ε_tot - q := by linarith
      have hδt_nn : 0 ≤ δ_t := div_nonneg hεt_nn hgap_t.le
      have hw_norm_le : Real.sqrt (dotProduct w w) ≤ δ_t := by
        have h1 : lam k * dotProduct w w =
            dotProduct w (S.mulVec uc - Muc) + dotProduct w (S.mulVec w) := by
          have hLHS : dotProduct w (S.mulVec (u k)) = lam k * dotProduct w w := by
            rw [hu_eig k, dotProduct_smul, smul_eq_mul]
            have hwu : dotProduct w (u k) = dotProduct w w := by
              have : u k = uc + w := by simp [w]
              conv_lhs => rw [this]
              rw [dotProduct_add, dotProduct_comm w uc, huc_w, zero_add]
            rw [hwu]
          have hRHS : dotProduct w (S.mulVec (u k)) =
              dotProduct w (S.mulVec uc - Muc) + dotProduct w (S.mulVec w) := by
            have : u k = uc + w := by simp [w]
            conv_lhs => rw [this]
            rw [Matrix.mulVec_add, dotProduct_add, dotProduct_sub, hMuc_w]
            ring
          linarith
        have hwSw : -q * dotProduct w w ≤ dotProduct w (S.mulVec w) := hlower_orth w hw_orth
        have hres_uc : dotProduct (S.mulVec uc - Muc) (S.mulVec uc - Muc) ≤ ε_tot ^ 2 := by
          have h := hvneg_res α
          rw [← huc_norm] at h
          have : ε_tot ^ 2 * dotProduct uc uc ≤ ε_tot ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left huc_le1 (sq_nonneg _)
          linarith
        have hwr : |dotProduct w (S.mulVec uc - Muc)| ≤ Real.sqrt (dotProduct w w) * ε_tot := by
          calc |dotProduct w (S.mulVec uc - Muc)|
              ≤ Real.sqrt (dotProduct w w) *
                  Real.sqrt (dotProduct (S.mulVec uc - Muc) (S.mulVec uc - Muc)) := hcs_abs _ _
            _ ≤ Real.sqrt (dotProduct w w) * Real.sqrt (ε_tot ^ 2) :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hres_uc) (Real.sqrt_nonneg _)
            _ = Real.sqrt (dotProduct w w) * ε_tot := by rw [Real.sqrt_sq hεt_nn]
        have hlam_k := hEneg_lam k hk
        have hineq : ((-μ_max) - ε_tot - q) * (Real.sqrt (dotProduct w w)) ^ 2 ≤ Real.sqrt (dotProduct w w) * ε_tot := by
          rw [Real.sq_sqrt hw_nn]
          have hwr_lb : -(Real.sqrt (dotProduct w w) * ε_tot) ≤ dotProduct w (S.mulVec uc - Muc) :=
            (abs_le.mp hwr).1
          nlinarith only [h1, hwSw, hwr_lb, hlam_k, hw_nn]
        by_cases hw0 : Real.sqrt (dotProduct w w) = 0
        · rw [hw0]; exact hδt_nn
        · have hw_pos : 0 < Real.sqrt (dotProduct w w) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hw0)
          rw [le_div_iff₀ hgap_t]
          nlinarith only [hineq, hw_pos, hgap_t]
      -- Bound `u k ⬝ᵥ B_S *ᵥ u k = ucᵀ B_S uc + 2 wᵀ B_S uc + wᵀ B_S w ≤ (1 - δ_t^2)(-b_t) + (2 δ_t + δ_t^2) C_B ≤ 0`!
      -- Use polarization `|2 wᵀ B_S uc| ≤ 2 C_B ‖w‖ ‖uc‖` (from `|xᵀ B_S x| ≤ C_B ‖x‖^2` on `t w ± t⁻¹ uc`!)
      have hcross_B : |dotProduct w (B_S.mulVec uc)| ≤ C_B * (Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct uc uc)) := by
        have hpol : ∀ t : ℝ, 0 < t →
            2 * |dotProduct w (B_S.mulVec uc)| ≤ C_B * (t * dotProduct w w + t⁻¹ * dotProduct uc uc) := by
          intro t ht
          have hsym_cross : dotProduct uc (B_S.mulVec w) = dotProduct w (B_S.mulVec uc) := by
            calc dotProduct uc (B_S.mulVec w)
                = dotProduct (uc ᵥ* B_S) w := Matrix.dotProduct_mulVec uc B_S w
              _ = dotProduct (B_Sᵀ.mulVec uc) w := by rw [← Matrix.mulVec_transpose]
              _ = dotProduct (B_S.mulVec uc) w := by rw [hB_symm]
              _ = dotProduct w (B_S.mulVec uc) := dotProduct_comm _ _
          let s := Real.sqrt t
          have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
          have hs2 : s ^ 2 = t := Real.sq_sqrt ht.le
          have hs_inv2 : (s⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hs2]
          have hp := (abs_le.mp (hB_op (s • w + s⁻¹ • uc))).2
          have hm := (abs_le.mp (hB_op (s • w - s⁻¹ • uc))).1
          -- `4 * wᵀ B_S uc = (s w + s⁻¹ uc)ᵀ B_S (s w + s⁻¹ uc) - (s w - s⁻¹ uc)ᵀ B_S (s w - s⁻¹ uc)`!
          have hdiff : dotProduct (s • w + s⁻¹ • uc) (B_S.mulVec (s • w + s⁻¹ • uc)) -
              dotProduct (s • w - s⁻¹ • uc) (B_S.mulVec (s • w - s⁻¹ • uc)) =
              4 * dotProduct w (B_S.mulVec uc) := by
            simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
              dotProduct_sub, add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, hsym_cross]
            have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs_pos.ne'
            linear_combination 4 * dotProduct w (B_S.mulVec uc) * hss
          have hnorm_sum : dotProduct (s • w + s⁻¹ • uc) (s • w + s⁻¹ • uc) +
              dotProduct (s • w - s⁻¹ • uc) (s • w - s⁻¹ • uc) =
              2 * (t * dotProduct w w + t⁻¹ * dotProduct uc uc) := by
            simp only [dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
              smul_dotProduct, dotProduct_smul, smul_eq_mul]
            have h1 : s * (s * dotProduct w w) = t * dotProduct w w := by rw [← mul_assoc, ← sq, hs2]
            have h2 : s⁻¹ * (s⁻¹ * dotProduct uc uc) = t⁻¹ * dotProduct uc uc := by rw [← mul_assoc, ← sq, hs_inv2]
            linarith only [h1, h2]
          have hp2 := (abs_le.mp (hB_op (s • w + s⁻¹ • uc))).1
          have hm2 := (abs_le.mp (hB_op (s • w - s⁻¹ • uc))).2
          have hns : C_B * (dotProduct (s • w + s⁻¹ • uc) (s • w + s⁻¹ • uc) +
              dotProduct (s • w - s⁻¹ • uc) (s • w - s⁻¹ • uc)) =
              2 * C_B * (t * dotProduct w w + t⁻¹ * dotProduct uc uc) := by
            rw [hnorm_sum]; ring
          have hns_exp : C_B * dotProduct (s • w + s⁻¹ • uc) (s • w + s⁻¹ • uc) +
              C_B * dotProduct (s • w - s⁻¹ • uc) (s • w - s⁻¹ • uc) =
              2 * C_B * (t * dotProduct w w + t⁻¹ * dotProduct uc uc) := by
            rw [← mul_add]; exact hns
          have habs : |dotProduct w (B_S.mulVec uc)| ≤ C_B * (t * dotProduct w w + t⁻¹ * dotProduct uc uc) / 2 :=
            abs_le.mpr ⟨by linarith only [hp2, hm2, hdiff, hns_exp], by linarith only [hp, hm, hdiff, hns_exp]⟩
          linarith only [habs]
        by_cases hw0 : dotProduct w w = 0
        · have hwz : w = 0 := by
            funext i
            have hi := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (w j)) |>.mp hw0 i (Finset.mem_univ i)
            exact mul_self_eq_zero.mp hi
          simp [hwz]
        · by_cases huc0 : dotProduct uc uc = 0
          · have hucz : uc = 0 := by
              funext i
              have hi := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (uc j)) |>.mp huc0 i (Finset.mem_univ i)
              exact mul_self_eq_zero.mp hi
            simp [hucz]
          · have hwp : 0 < dotProduct w w := lt_of_le_of_ne hw_nn (Ne.symm hw0)
            have hucp : 0 < dotProduct uc uc := lt_of_le_of_ne huc_nn (Ne.symm huc0)
            let t := Real.sqrt (dotProduct uc uc) / Real.sqrt (dotProduct w w)
            have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hucp) (Real.sqrt_pos.mpr hwp)
            have h := hpol t ht
            have heq : t * dotProduct w w + t⁻¹ * dotProduct uc uc =
                2 * (Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct uc uc)) := by
              dsimp only [t]
              have hsw : Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct w w) = dotProduct w w :=
                Real.mul_self_sqrt hw_nn
              have hsu : Real.sqrt (dotProduct uc uc) * Real.sqrt (dotProduct uc uc) = dotProduct uc uc :=
                Real.mul_self_sqrt huc_nn
              have hsw_ne : Real.sqrt (dotProduct w w) ≠ 0 := (Real.sqrt_pos.mpr hwp).ne'
              have hsu_ne : Real.sqrt (dotProduct uc uc) ≠ 0 := (Real.sqrt_pos.mpr hucp).ne'
              field_simp
              nlinarith only [hsw, hsu]
            rw [heq] at h
            linarith only [h]
      have hB_exp : dotProduct (u k) (B_S.mulVec (u k)) =
          dotProduct uc (B_S.mulVec uc) + 2 * dotProduct w (B_S.mulVec uc) + dotProduct w (B_S.mulVec w) := by
        have hu_eq : u k = uc + w := by simp [w]
        have hsym_cross : dotProduct uc (B_S.mulVec w) = dotProduct w (B_S.mulVec uc) := by
          calc dotProduct uc (B_S.mulVec w)
              = dotProduct (uc ᵥ* B_S) w := Matrix.dotProduct_mulVec uc B_S w
            _ = dotProduct (B_Sᵀ.mulVec uc) w := by rw [← Matrix.mulVec_transpose]
            _ = dotProduct (B_S.mulVec uc) w := by rw [hB_symm]
            _ = dotProduct w (B_S.mulVec uc) := dotProduct_comm _ _
        conv_lhs => rw [hu_eq]
        rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym_cross]
        ring
      have hw_sq_le : dotProduct w w ≤ δ_t ^ 2 := by
        rw [← Real.sq_sqrt hw_nn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hw_norm_le 2
      have huc_sq_le1 : Real.sqrt (dotProduct uc uc) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt huc_le1
      have huc_B : dotProduct uc (B_S.mulVec uc) ≤ -b_t * (1 - δ_t ^ 2) := by
        have h1 := hB_vneg α
        rw [← huc_norm] at h1
        have h2 : 1 - δ_t ^ 2 ≤ dotProduct uc uc := by linarith only [hpyth, hw_sq_le]
        nlinarith only [h1, h2, hb_t_nn]
      have hcross_le : dotProduct w (B_S.mulVec uc) ≤ C_B * δ_t := by
        have h1 : Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct uc uc) ≤ δ_t * 1 :=
          mul_le_mul hw_norm_le huc_sq_le1 (Real.sqrt_nonneg _) hδt_nn
        have h2 := (abs_le.mp hcross_B).2
        nlinarith only [h1, h2, hCB]
      have hBw : dotProduct w (B_S.mulVec w) ≤ C_B * δ_t ^ 2 :=
        ((abs_le.mp (hB_op w)).2).trans (mul_le_mul_of_nonneg_left hw_sq_le hCB)
      linarith only [hB_exp, huc_B, hcross_le, hBw, hneg_ineq]
  -- Step 6: Bulk Frobenius bound & final even-`L ≥ L₀` trace bounds!
  intro L hL_even hL_ge
  have hL4 : 4 ≤ L := by omega
  rcases hL_even with ⟨mL, hmL⟩
  have hLm2_even : Even (L - 2) := ⟨mL - 1, by omega⟩
  have hspecL := symm_trace_pow_and_mul_pow hS B_S L
  have hspecLm2 := symm_trace_pow_and_mul_pow hS B_S (L - 2)
  have hspec2 := symm_trace_pow_and_mul_pow hS B_S 2
  constructor
  · -- `0 < Tr(S^L)`: every `lam k ^ L ≥ 0` (even `L`) and `lam k₀ ^ L > 0`!
    rw [hspecL.1]
    have hnn : ∀ k : ι, 0 ≤ lam k ^ L := fun k => by
      rw [hmL, ← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg _) mL
    have hk0_pos : 0 < lam k₀ ^ L := pow_pos (by linarith) L
    calc (0 : ℝ) < lam k₀ ^ L := hk0_pos
      _ ≤ ∑ k : ι, lam k ^ L := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ k₀)
  · -- `Tr(B_S * S^(L-2)) ≤ 0`!
    rw [hspecLm2.2]
    let E_bulk : Finset ι := (Finset.univ.erase k₀) \ E_neg
    have hk0_not_Eneg : k₀ ∉ E_neg := fun h => by
      have := (Finset.mem_filter.mp h).2; linarith
    have hEneg_sub_erase : E_neg ⊆ Finset.univ.erase k₀ := fun k hk =>
      Finset.mem_erase.mpr ⟨fun heq => hk0_not_Eneg (heq ▸ hk), Finset.mem_univ k⟩
    have hsplit : ∑ k : ι, dotProduct (u k) (B_S.mulVec (u k)) * lam k ^ (L - 2) =
        dotProduct (u k₀) (B_S.mulVec (u k₀)) * lam k₀ ^ (L - 2) +
        (∑ k ∈ E_neg, dotProduct (u k) (B_S.mulVec (u k)) * lam k ^ (L - 2)) +
        (∑ k ∈ E_bulk, dotProduct (u k) (B_S.mulVec (u k)) * lam k ^ (L - 2)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), ← Finset.sum_sdiff hEneg_sub_erase]
      ring
    rw [hsplit]
    have hpow_nn : ∀ k : ι, 0 ≤ lam k ^ (L - 2) := fun k => by
      rcases hLm2_even with ⟨t, ht⟩
      rw [ht, ← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg _) t
    -- Term 1 (singlet): `≤ -b_0_eff * μ_0^(L-2)`
    have hT1 : dotProduct (u k₀) (B_S.mulVec (u k₀)) * lam k₀ ^ (L - 2) ≤ -b_0_eff * μ_0 ^ (L - 2) := by
      have hpow_ge : μ_0 ^ (L - 2) ≤ lam k₀ ^ (L - 2) :=
        pow_le_pow_left₀ (by linarith only [hq_pos, hμ0_gt]) hlam_k0_ge (L - 2)
      nlinarith only [hB_uk0, hpow_ge, hb0eff_pos, hpow_nn k₀]
    -- Term 2 (negative modes): `≤ 0`
    have hT2 : ∑ k ∈ E_neg, dotProduct (u k) (B_S.mulVec (u k)) * lam k ^ (L - 2) ≤ 0 :=
      Finset.sum_nonpos fun k hk => mul_nonpos_of_nonpos_of_nonneg (hEneg_B_le k hk) (hpow_nn k)
    -- Term 3 (bulk `|lam k| ≤ q`): `≤ C_B * F2_ub * q^(L-4)`
    have hbulk_f2 : ∑ k ∈ E_bulk, lam k ^ 2 ≤ F2_ub := by
      have htr2 : Matrix.trace (S * S) = ∑ k : ι, lam k ^ 2 := by
        rw [← sq]; exact hspec2.1
      have hpart2 : ∑ k : ι, lam k ^ 2 = lam k₀ ^ 2 + (∑ k ∈ E_neg, lam k ^ 2) + (∑ k ∈ E_bulk, lam k ^ 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), ← Finset.sum_sdiff hEneg_sub_erase]; ring
      have hk0_sq : μ_0 ^ 2 ≤ lam k₀ ^ 2 := pow_le_pow_left₀ (by linarith) hlam_k0_ge 2
      have hneg_sq : (r_neg : ℝ) * ((-μ_max) - ε_tot) ^ 2 ≤ ∑ k ∈ E_neg, lam k ^ 2 := by
        have h1 : ∀ k ∈ E_neg, ((-μ_max) - ε_tot) ^ 2 ≤ lam k ^ 2 := fun k hk => by
          have hl := hEneg_lam k hk
          have hpos : 0 ≤ (-μ_max) - ε_tot := by linarith
          have hge : (-μ_max) - ε_tot ≤ -lam k := by linarith
          have hsq := pow_le_pow_left₀ hpos hge 2
          simpa using hsq
        calc (r_neg : ℝ) * ((-μ_max) - ε_tot) ^ 2
            = (E_neg.card : ℝ) * ((-μ_max) - ε_tot) ^ 2 := by rw [hEneg_card]
          _ = ∑ _k ∈ E_neg, ((-μ_max) - ε_tot) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ k ∈ E_neg, lam k ^ 2 := Finset.sum_le_sum h1
      linarith
    have hT3 : ∑ k ∈ E_bulk, dotProduct (u k) (B_S.mulVec (u k)) * lam k ^ (L - 2) ≤
        C_B * F2_ub * q ^ (L - 4) := by
      have hterm : ∀ k ∈ E_bulk, dotProduct (u k) (B_S.mulVec (u k)) * lam k ^ (L - 2) ≤
          C_B * (lam k ^ 2 * q ^ (L - 4)) := fun k hk => by
        have hnot_k0 : k ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).1
        have hnot_neg : k ∉ E_neg := (Finset.mem_sdiff.mp hk).2
        have hle_q : lam k ≤ q := hother_le_q k hnot_k0
        have hge_negq : -q ≤ lam k := by
          by_contra hlt; push Not at hlt
          exact hnot_neg (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
        have habs_le : |lam k| ≤ q := abs_le.mpr ⟨hge_negq, hle_q⟩
        have hpow_le : lam k ^ (L - 2) ≤ lam k ^ 2 * q ^ (L - 4) := by
          have hexp : L - 2 = 2 + (L - 4) := by omega
          rw [hexp, pow_add]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hLm4_even : Even (L - 4) := ⟨mL - 2, by omega⟩
          rcases hLm4_even with ⟨s, hs⟩
          have heq : lam k ^ (L - 4) = |lam k| ^ (L - 4) := by
            rw [hs, ← two_mul, pow_mul, pow_mul, sq_abs]
          rw [heq]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_le (L - 4)
        have hBu : dotProduct (u k) (B_S.mulVec (u k)) ≤ C_B := by
          have h := (abs_le.mp (hB_op (u k))).2
          have hu1 : dotProduct (u k) (u k) = 1 := by simpa using hu_orth k k
          rwa [hu1, mul_one] at h
        calc dotProduct (u k) (B_S.mulVec (u k)) * lam k ^ (L - 2)
            ≤ C_B * lam k ^ (L - 2) := mul_le_mul_of_nonneg_right hBu (hpow_nn k)
          _ ≤ C_B * (lam k ^ 2 * q ^ (L - 4)) := mul_le_mul_of_nonneg_left hpow_le hCB
      calc ∑ k ∈ E_bulk, dotProduct (u k) (B_S.mulVec (u k)) * lam k ^ (L - 2)
          ≤ ∑ k ∈ E_bulk, C_B * (lam k ^ 2 * q ^ (L - 4)) := Finset.sum_le_sum hterm
        _ = C_B * (∑ k ∈ E_bulk, lam k ^ 2) * q ^ (L - 4) := by
            rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
        _ ≤ C_B * F2_ub * q ^ (L - 4) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbulk_f2 hCB) (pow_nonneg hq_pos.le _)
    -- Scale `henv` from `L₀` to `L ≥ L₀` using `q < μ_0`!
    have henv_L : C_B * F2_ub * q ^ (L - 4) ≤ b_0_eff * μ_0 ^ (L - 2) := by
      have hdiff : L - 4 = (L₀ - 4) + (L - L₀) := by omega
      have hdiff2 : L - 2 = (L₀ - 2) + (L - L₀) := by omega
      rw [hdiff, hdiff2, pow_add, pow_add]
      have hq_le_μ : q ^ (L - L₀) ≤ μ_0 ^ (L - L₀) := pow_le_pow_left₀ hq_pos.le hμ0_gt.le (L - L₀)
      calc C_B * F2_ub * (q ^ (L₀ - 4) * q ^ (L - L₀))
          = (C_B * F2_ub * q ^ (L₀ - 4)) * q ^ (L - L₀) := by ring
        _ ≤ (b_0_eff * μ_0 ^ (L₀ - 2)) * q ^ (L - L₀) :=
            mul_le_mul_of_nonneg_right henv (pow_nonneg hq_pos.le _)
        _ ≤ (b_0_eff * μ_0 ^ (L₀ - 2)) * μ_0 ^ (L - L₀) :=
            mul_le_mul_of_nonneg_left hq_le_μ (mul_nonneg hb0eff_pos.le (pow_nonneg (by linarith) _))
        _ = b_0_eff * (μ_0 ^ (L₀ - 2) * μ_0 ^ (L - L₀)) := by ring
    linarith

/-- Specialization of `symm_spectral_envelope_even_multi` to a single degenerate negative shift `μ_t`. -/
theorem symm_spectral_envelope_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (B_S : Matrix ι ι ℝ)
    {C_B q μ_0 μ_t ε_0 ε_tot b_0 b_0_eff b_t norm_Bv0 : ℝ}
    (hCB : 0 ≤ C_B) (hB_op : ∀ x : ι → ℝ, |dotProduct x (B_S.mulVec x)| ≤ C_B * dotProduct x x)
    (hq_pos : 0 < q) (hμ0_gt : q < μ_0) (hμt_lt : μ_t < -q)
    (v_0 : ι → ℝ) (hv0_unit : dotProduct v_0 v_0 = 1)
    {r_neg : ℕ} (v_neg : Fin r_neg → (ι → ℝ))
    (hvneg_orth : ∀ m m' : Fin r_neg, dotProduct (v_neg m) (v_neg m') = if m = m' then 1 else 0)
    (hv0_neg_orth : ∀ m : Fin r_neg, dotProduct v_0 (v_neg m) = 0)
    (hS_def : ∀ x : ι → ℝ,
      |dotProduct x (S.mulVec x) - μ_0 * (dotProduct v_0 x) ^ 2 -
        ∑ m : Fin r_neg, μ_t * (dotProduct (v_neg m) x) ^ 2| ≤ q * dotProduct x x)
    (hv0_ray_ge : μ_0 ≤ dotProduct v_0 (S.mulVec v_0))
    (hε0_nn : 0 ≤ ε_0) (hε0_lt : ε_0 < μ_0 - q)
    (hr0 : dotProduct (S.mulVec v_0 - μ_0 • v_0) (S.mulVec v_0 - μ_0 • v_0) ≤ ε_0 ^ 2)
    (hB_symm : B_Sᵀ = B_S)
    (hBv0_norm : dotProduct (B_S.mulVec v_0) (B_S.mulVec v_0) ≤ norm_Bv0 ^ 2) (hBv0_nn : 0 ≤ norm_Bv0)
    (hB_v0 : dotProduct v_0 (B_S.mulVec v_0) ≤ -b_0) (hb0_pos : 0 < b_0) (hb0eff_pos : 0 < b_0_eff)
    (hB_v0_eff :
      let δ_0 := ε_0 / (μ_0 - q)
      2 * δ_0 * norm_Bv0 + δ_0 ^ 2 * (C_B + b_0) ≤ b_0 - b_0_eff)
    (hεt_nn : 0 ≤ ε_tot) (hεt_lt : ε_tot < (-μ_t) - q)
    (hrt : ∑ m : Fin r_neg,
      dotProduct (S.mulVec (v_neg m) - μ_t • v_neg m) (S.mulVec (v_neg m) - μ_t • v_neg m) ≤ ε_tot ^ 2)
    (hb_t_nn : 0 ≤ b_t)
    (hB_vneg : ∀ α : Fin r_neg → ℝ,
      dotProduct (∑ m : Fin r_neg, α m • v_neg m) (B_S.mulVec (∑ m : Fin r_neg, α m • v_neg m)) ≤
        -b_t * ∑ m : Fin r_neg, (α m) ^ 2)
    (hB_vneg_neg :
      let δ_t := ε_tot / ((-μ_t) - ε_tot - q)
      r_neg = 0 ∨ (1 - δ_t ^ 2) * (-b_t) + (2 * δ_t + δ_t ^ 2) * C_B ≤ 0)
    {L₀ : ℕ} (hL₀_4 : 4 ≤ L₀)
    {F2_ub : ℝ} (hF2_nn : 0 ≤ F2_ub)
    (hF2_le : Matrix.trace (S * S) - μ_0 ^ 2 - (r_neg : ℝ) * ((-μ_t) - ε_tot) ^ 2 ≤ F2_ub)
    (henv : C_B * F2_ub * q ^ (L₀ - 4) ≤ b_0_eff * μ_0 ^ (L₀ - 2)) :
    ∀ {L : ℕ}, Even L → L₀ ≤ L →
      0 < Matrix.trace (S ^ L) ∧ Matrix.trace (B_S * S ^ (L - 2)) ≤ 0 :=
  symm_spectral_envelope_even_multi hS B_S hCB hB_op hq_pos hμ0_gt hμt_lt v_0 hv0_unit
    (fun _ => μ_t) (fun _ => le_rfl) v_neg hvneg_orth hv0_neg_orth hS_def hv0_ray_ge
    hε0_nn hε0_lt hr0 hB_symm hBv0_norm hBv0_nn hB_v0 hb0_pos hb0eff_pos hB_v0_eff
    hεt_nn hεt_lt hrt hb_t_nn hB_vneg hB_vneg_neg hL₀_4 hF2_nn hF2_le henv

end HaldaneMacroBand.Spin1MPS

