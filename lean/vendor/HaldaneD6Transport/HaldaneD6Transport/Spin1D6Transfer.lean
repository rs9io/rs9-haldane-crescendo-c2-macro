import PurityBootstrap.Spin1Transfer
import Mathlib.Tactic

/-!
# Concrete Spin-1 `D_6` 5-Sector Simultaneous Compactness Theorem (`RS9-1431`)

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
Date: 1 December 2026

Formalizes the exact dihedral `D_6` (`|D_6| = 12`) 5-sector symmetry reduction and simultaneous
transfer-operator compactness theorem for the concrete physical spin-1 Hamiltonian `H_spin1`:

1. Defines concrete `3 × 3` axial `O(2) ⊂ SO(3)` rotations:
   - `rot6 = R_z(π/3)` (`rot6^6 = 1`, `rot6^3 = rotZ`),
   - `rot6_2 = R_z(2π/3) = rot6 * rot6`,
   - `rot12 = R_z(π/6)` (`rot12^2 = rot6`, pairing the 1D irreps `B_1 ≅ B_2`),
   and proves `IsAxialRot` for all three plus all `D_6` and half-step group relations.
2. Uses exact cyclic `C_6` polynomial convolution (`poly6`) to build the 8 commuting real
   symmetric orthogonal projections `PA1, PA2, PB1, PB2, PE1p, PE1m, PE2p, PE2m` on `Word (m + 1)`.
3. Proves exact algebraic isospectrality commuting with `K_mat`:
   - `PB1 ≅ PB2` via the axial half-step `U12 = U_mat (m + 1) rot12`,
   - `PE1p ≅ PE1m` via the skew-orthogonal operator `J1 = (1 / √3) • (U1 - U1ᵀ) * QE1`,
   - `PE2p ≅ PE2m` via the skew-orthogonal operator `J2 = (1 / √3) • (U2 - U2ᵀ) * QE2`.
4. Applies `l2_seq_compact_moments` simultaneously across `Fin 5` in the canonical order
   `[0: A1, 1: A2, 2: B, 3: E1, 4: E2]` (matching `rs9-haldane-d0375-sdp`), proving
   **`spin1_D6_sector_moments`**: for arbitrary `D, a : ℝ` and `b > 0`, there exist five real
   eigenvalue families `lam : Fin 5 → ℕ → ℝ` with `Summable (fun i => |lam s i| ^ n)` for all
   `n ≥ 4`, simultaneously reproducing all 5 twisted physical partition functions
   `Z_spin1 n _ D a g b` (`g ∈ {rotI, rotZ, rotX, rot6, rot6_2}`) for EVERY `n ≥ 4` (even & odd)!
-/

namespace HaldaneD6Transport.Spin1D6Transfer

open scoped BigOperators Matrix
open Matrix Filter Topology
open PurityBootstrap.Spin1Hamiltonian PurityBootstrap.Spin1Compactness PurityBootstrap.Spin1Transfer

/-! ## Section 1: Concrete `3 × 3` Axial Rotations `rot6`, `rot6_2`, `rot12` & Group Relations -/

private lemma sqrt3_half_sq : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 3 / 4 := by
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  linarith

/-- `R_z(π/3) ∈ D_6 ⊂ O(2) ⊂ SO(3)`. -/
noncomputable def rot6 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, -(Real.sqrt 3 / 2), 0;
     Real.sqrt 3 / 2, 1 / 2, 0;
     0, 0, 1]

/-- `R_z(2π/3) = rot6 * rot6 ∈ D_6 ⊂ O(2) ⊂ SO(3)`. -/
noncomputable def rot6_2 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(1 / 2), -(Real.sqrt 3 / 2), 0;
     Real.sqrt 3 / 2, -(1 / 2), 0;
     0, 0, 1]

/-- `R_z(π/6) ∈ O(2) ⊂ SO(3)` (`rot12^2 = rot6`, pairs `B_1 ↔ B_2` of `D_6`). -/
noncomputable def rot12 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sqrt 3 / 2, -(1 / 2), 0;
     1 / 2, Real.sqrt 3 / 2, 0;
     0, 0, 1]

lemma isAxialRot_rot6 : IsAxialRot rot6 where
  orth_right := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, rot6, Fin.sum_univ_three] <;> linarith [sqrt3_half_sq]
  orth_left := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, rot6, Fin.sum_univ_three] <;> linarith [sqrt3_half_sq]
  cov α := by
    fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, rot6, G_mat, Fin.sum_univ_three] <;> linarith [sqrt3_half_sq]
  pres_SzSq := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul_diagonal, rot6, SzSq_mat, Fin.sum_univ_three] <;>
      linarith [sqrt3_half_sq]

lemma isAxialRot_rot6_2 : IsAxialRot rot6_2 where
  orth_right := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, rot6_2, Fin.sum_univ_three] <;> linarith [sqrt3_half_sq]
  orth_left := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, rot6_2, Fin.sum_univ_three] <;> linarith [sqrt3_half_sq]
  cov α := by
    fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, rot6_2, G_mat, Fin.sum_univ_three] <;> linarith [sqrt3_half_sq]
  pres_SzSq := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul_diagonal, rot6_2, SzSq_mat, Fin.sum_univ_three] <;>
      linarith [sqrt3_half_sq]

lemma isAxialRot_rot12 : IsAxialRot rot12 where
  orth_right := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, rot12, Fin.sum_univ_three] <;> linarith [sqrt3_half_sq]
  orth_left := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, rot12, Fin.sum_univ_three] <;> linarith [sqrt3_half_sq]
  cov α := by
    fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, rot12, G_mat, Fin.sum_univ_three] <;> linarith [sqrt3_half_sq]
  pres_SzSq := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul_diagonal, rot12, SzSq_mat, Fin.sum_univ_three] <;>
      linarith [sqrt3_half_sq]

lemma rot6_sq : rot6 * rot6 = rot6_2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rot6, rot6_2, Fin.sum_univ_three] <;> linarith [sqrt3_half_sq]

lemma rot6_mul_rot6_2 : rot6 * rot6_2 = rotZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rot6, rot6_2, rotZ, Fin.sum_univ_three] <;> linarith [sqrt3_half_sq]

lemma rot6_mul_rotZ : rot6 * rotZ = rot6_2ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rot6, rot6_2, rotZ, Fin.sum_univ_three]

lemma rot6_mul_rot6_2T : rot6 * rot6_2ᵀ = rot6ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rot6, rot6_2, Fin.sum_univ_three] <;> linarith [sqrt3_half_sq]

lemma rotX_mul_rot6_mul_rotX : rotX * rot6 * rotX = rot6ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rotX, rot6, Fin.sum_univ_three]

lemma rot12_mul_rot6 : rot12 * rot6 = rot6 * rot12 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rot12, rot6, Fin.sum_univ_three] <;> ring

lemma rot12_mul_rotX_mul_rot12T : rot12 * rotX * rot12ᵀ = rot6 * rotX := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rot12, rotX, rot6, Fin.sum_univ_three] <;> linarith [sqrt3_half_sq]

/-! ## Section 2: Cyclic `C_6` Polynomial Convolution Algebra (`r ^ 6 = 1`) -/

section Poly6

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Cyclic `C_6` polynomial `∑_{k=0}^5 c_k • r^k`. -/
def poly6 (r : Matrix n n ℝ) (c : Fin 6 → ℝ) : Matrix n n ℝ :=
  ∑ k : Fin 6, c k • r ^ k.val

private lemma pow_mod6 {r : Matrix n n ℝ} (hr6 : r ^ 6 = 1) (m : ℕ) :
    r ^ m = r ^ (m % 6) := by
  have hdiv := Nat.div_add_mod m 6
  conv_lhs => rw [← hdiv, pow_add, pow_mul, hr6, one_pow, Matrix.one_mul]

private lemma poly6_add (r : Matrix n n ℝ) (a b : Fin 6 → ℝ) :
    poly6 r a + poly6 r b = poly6 r (fun k => a k + b k) := by
  unfold poly6
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => (add_smul _ _ _).symm

private lemma poly6_sub (r : Matrix n n ℝ) (a b : Fin 6 → ℝ) :
    poly6 r a - poly6 r b = poly6 r (fun k => a k - b k) := by
  unfold poly6
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => (sub_smul _ _ _).symm

private lemma poly6_smul (r : Matrix n n ℝ) (s : ℝ) (a : Fin 6 → ℝ) :
    s • poly6 r a = poly6 r (fun k => s * a k) := by
  unfold poly6
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => smul_smul s (a k) _

private lemma poly6_mul {r : Matrix n n ℝ} (hr6 : r ^ 6 = 1) (a b : Fin 6 → ℝ) :
    poly6 r a * poly6 r b = poly6 r (fun k => ∑ i : Fin 6, a i * b (k - i)) := by
  unfold poly6
  rw [Matrix.sum_mul]
  simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add]
  have hrew : ∀ i j : Fin 6, r ^ (i.val + j.val) = r ^ (i + j).val := fun i j => by
    rw [pow_mod6 hr6 (i.val + j.val)]; rfl
  simp_rw [hrew]
  -- Reindex `j ↦ k - i`
  have hbij : ∀ i : Fin 6,
      ∑ j : Fin 6, (a i * b j) • r ^ (i + j).val =
      ∑ k : Fin 6, (a i * b (k - i)) • r ^ k.val := fun i => by
    refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun j => ?_
    simp [add_sub_cancel_left]
  simp_rw [hbij]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_smul.symm

private lemma poly6_transpose {r : Matrix n n ℝ} (hr6 : r ^ 6 = 1) (hrT : rᵀ = r ^ 5)
    (a : Fin 6 → ℝ) :
    (poly6 r a)ᵀ = poly6 r (fun k => a (-k)) := by
  unfold poly6
  rw [Matrix.transpose_sum]
  have hpowT : ∀ k : Fin 6, (r ^ k.val)ᵀ = r ^ (-k).val := fun k => by
    rw [Matrix.transpose_pow, hrT, ← pow_mul, pow_mod6 hr6]
    congr 1
    fin_cases k <;> decide
  simp_rw [Matrix.transpose_smul, hpowT]
  refine Fintype.sum_equiv (Equiv.neg (Fin 6)) _ _ fun k => ?_
  simp

private lemma poly6_comm_mat {r M : Matrix n n ℝ} (hcomm : M * r = r * M) (a : Fin 6 → ℝ) :
    M * poly6 r a = poly6 r a * M := by
  unfold poly6
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  exact (Commute.pow_right hcomm k.val).eq

private lemma poly6_conj_X {r X : Matrix n n ℝ} (hr6 : r ^ 6 = 1)
    (hX2 : X * X = 1) (hXrX : X * r * X = r ^ 5) (a : Fin 6 → ℝ) :
    X * poly6 r a = poly6 r (fun k => a (-k)) * X := by
  have hXr_pow : ∀ k : Fin 6, X * r ^ k.val = r ^ (-k).val * X := by
    have hXr : X * r = r ^ 5 * X := by
      calc X * r = (X * r * X) * X := by rw [Matrix.mul_assoc, hX2, Matrix.mul_one]
        _ = r ^ 5 * X := by rw [hXrX]
    intro k
    have hpow : ∀ m : ℕ, X * r ^ m = (r ^ 5) ^ m * X := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hXr, ← Matrix.mul_assoc]
    rw [hpow k.val, ← pow_mul, pow_mod6 hr6]
    congr 2
    fin_cases k <;> decide
  unfold poly6
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, hXr_pow]
  refine Fintype.sum_equiv (Equiv.neg (Fin 6)) _ _ fun k => ?_
  simp

/-- Abstract algebraic pairing for 2D `D_6` irreps (`E_1`, `E_2`): if `D ∈ C_6` anticommutes with
`X`, commutes with `K`, and satisfies `D^2 * Q = (-3) • Q`, then `Tr(Q X_- K^n) = Tr(Q X_+ K^n)`. -/
private lemma poly6_trace_E_pair {n : Type*} [Fintype n] [DecidableEq n]
    {r X K : Matrix n n ℝ} (hr6 : r ^ 6 = 1) (hX2 : X * X = 1)
    (hXrX : X * r * X = r ^ 5) (hKr : r * K = K * r)
    (cQ cD : Fin 6 → ℝ) (hcQ_even : ∀ k : Fin 6, cQ (-k) = cQ k)
    (hcD_odd : ∀ k : Fin 6, cD (-k) = -cD k)
    (hD2Q : poly6 r cD * poly6 r cD * poly6 r cQ = (-3 : ℝ) • poly6 r cQ)
    (pow : ℕ) :
    Matrix.trace ((poly6 r cQ * ((1 / 2 : ℝ) • (1 - X))) * K ^ pow) =
    Matrix.trace ((poly6 r cQ * ((1 / 2 : ℝ) • (1 + X))) * K ^ pow) := by
  set Q := poly6 r cQ
  set D := poly6 r cD
  set Xp := (1 / 2 : ℝ) • (1 + X)
  set Xm := (1 / 2 : ℝ) • (1 - X)
  have hQX : X * Q = Q * X := by
    dsimp [Q]; rw [poly6_conj_X hr6 hX2 hXrX]; congr 2; funext k; exact hcQ_even k
  have hQ_Xm : Q * Xm = Xm * Q := by
    dsimp [Xm]; rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hQX]
  have hDX : X * D = -D * X := by
    have h := poly6_conj_X hr6 hX2 hXrX cD
    have hneg : poly6 r (fun k => cD (-k)) = -D := by
      dsimp [D]; rw [← neg_one_smul ℝ, poly6_smul]; congr 1; funext k; rw [hcD_odd k]; ring
    rw [hneg] at h; exact h
  have hD_X : D * X = -(X * D) := by
    have h1 : D * X = (X * X) * D * X := by rw [hX2, Matrix.one_mul]
    calc D * X = X * (X * D) * X := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = X * (-D * X) * X := by rw [hDX]
      _ = -(X * D * (X * X)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(X * D) := by rw [hX2, Matrix.mul_one]
  have hD_Xp : D * Xp = Xm * D := by
    dsimp [Xp, Xm]; rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
    rw [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hD_X]; abel
  have hD_Q : D * Q = Q * D := by
    dsimp [D, Q]; rw [poly6_mul hr6, poly6_mul hr6]
    congr 1; funext k
    refine Fintype.sum_equiv (Equiv.subLeft k) _ _ fun i => ?_
    simp [sub_sub_cancel, mul_comm]
  have hD_K : D * K = K * D := (poly6_comm_mat hKr.symm cD).symm
  have hD_Kn : D * K ^ pow = K ^ pow * D := (Commute.pow_right hD_K pow).eq
  have hQ_D2 : Q * (D * D) = D * D * Q := by
    calc Q * (D * D) = (Q * D) * D := (Matrix.mul_assoc _ _ _).symm
      _ = (D * Q) * D := by rw [← hD_Q]
      _ = D * (Q * D) := Matrix.mul_assoc _ _ _
      _ = D * (D * Q) := by rw [← hD_Q]
      _ = D * D * Q := (Matrix.mul_assoc _ _ _).symm
  have hD_conj : D * (Q * Xp) * D = (-3 : ℝ) • (Q * Xm) := by
    calc D * (Q * Xp) * D = (D * Q) * Xp * D := by rw [← Matrix.mul_assoc D Q Xp]
      _ = Q * (D * Xp) * D := by rw [hD_Q, Matrix.mul_assoc Q D Xp]
      _ = Q * (Xm * D) * D := by rw [hD_Xp]
      _ = (Q * Xm) * (D * D) := by simp only [Matrix.mul_assoc]
      _ = (Xm * Q) * (D * D) := by rw [hQ_Xm]
      _ = Xm * (Q * (D * D)) := Matrix.mul_assoc _ _ _
      _ = Xm * (D * D * Q) := by rw [hQ_D2]
      _ = Xm * ((-3 : ℝ) • Q) := by rw [hD2Q]
      _ = (-3 : ℝ) • (Xm * Q) := Matrix.mul_smul _ _ _
      _ = (-3 : ℝ) • (Q * Xm) := by rw [← hQ_Xm]
  have htr_3 : (-3 : ℝ) * Matrix.trace ((Q * Xm) * K ^ pow) =
      (-3 : ℝ) * Matrix.trace ((Q * Xp) * K ^ pow) := by
    calc (-3 : ℝ) * Matrix.trace ((Q * Xm) * K ^ pow)
        = Matrix.trace (((-3 : ℝ) • (Q * Xm)) * K ^ pow) := by
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      _ = Matrix.trace ((D * (Q * Xp) * D) * K ^ pow) := by rw [hD_conj]
      _ = Matrix.trace (D * ((Q * Xp) * D * K ^ pow)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((Q * Xp) * D * K ^ pow) * D) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Q * Xp) * (D * K ^ pow * D)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Q * Xp) * (K ^ pow * (D * D))) := by
            rw [hD_Kn]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((D * D) * (Q * Xp)) * K ^ pow) := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm ((Q * Xp) * K ^ pow) (D * D)]
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((D * D * Q) * Xp) * K ^ pow) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((((-3 : ℝ) • Q) * Xp) * K ^ pow) := by rw [hD2Q]
      _ = (-3 : ℝ) * Matrix.trace ((Q * Xp) * K ^ pow) := by
            rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  linarith

end Poly6

/-! ## Section 3: Concrete `D_6` 5-Sector Simultaneous Compactness Theorem -/

/-- Exact `D_6` (`|D_6| = 12`) 5-sector moment projection weights in canonical order
`[0: A1, 1: A2, 2: B, 3: E1, 4: E2]` from raw seam traces `(I, Z, X, R1, R2)`:
- `A1 = (I + Z + 6 X + 2 R1 + 2 R2) / 12` (L1 norm `1`),
- `A2 = (I + Z - 6 X + 2 R1 + 2 R2) / 12` (L1 norm `1`),
- `B  = (I - Z - 2 R1 + 2 R2) / 12`       (L1 norm `1/2`),
- `E1 = (I - Z + R1 - R2) / 6`            (L1 norm `2/3`),
- `E2 = (I + Z - R1 - R2) / 6`            (L1 norm `2/3`). -/
def d6SectorProj (I Z X R1 R2 : ℚ) : Fin 5 → ℚ
  | ⟨0, _⟩ => (I + Z + 6 * X + 2 * R1 + 2 * R2) / 12
  | ⟨1, _⟩ => (I + Z - 6 * X + 2 * R1 + 2 * R2) / 12
  | ⟨2, _⟩ => (I - Z - 2 * R1 + 2 * R2) / 12
  | ⟨3, _⟩ => (I - Z + R1 - R2) / 6
  | ⟨4, _⟩ => (I + Z - R1 - R2) / 6

/-- Exact `L1` error amplification factors `(1, 1, 1/2, 2/3, 2/3)` of the `D_6` inverse character map. -/
def d6SectorEpsFactor : Fin 5 → ℚ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1 / 2
  | ⟨3, _⟩ => 2 / 3
  | ⟨4, _⟩ => 2 / 3

/-- Exact `D_6` sector-projection error bound: if the 5 raw traces match centers `(I, Z, X, R1, R2)`
within `ε`, then every sector moment `s : Fin 5` matches `d6SectorProj ... s` within
`d6SectorEpsFactor s * ε`. -/
lemma d6_sector_error_from_raw {m0 m1 m2 m3 m4 : ℝ} {cI cZ cX cR1 cR2 eps : ℚ}
    (hI  : |(m0 + m1 + 2 * m2 + 2 * m3 + 2 * m4) - (cI : ℝ)| ≤ (eps : ℝ))
    (hZ  : |(m0 + m1 - 2 * m2 - 2 * m3 + 2 * m4) - (cZ : ℝ)| ≤ (eps : ℝ))
    (hX  : |(m0 - m1) - (cX : ℝ)| ≤ (eps : ℝ))
    (hR1 : |(m0 + m1 - 2 * m2 + m3 - m4) - (cR1 : ℝ)| ≤ (eps : ℝ))
    (hR2 : |(m0 + m1 + 2 * m2 - m3 - m4) - (cR2 : ℝ)| ≤ (eps : ℝ)) :
    ∀ s : Fin 5,
      |([m0, m1, m2, m3, m4].getD s.val 0) - (d6SectorProj cI cZ cX cR1 cR2 s : ℝ)| ≤
        ((d6SectorEpsFactor s * eps : ℚ) : ℝ) := by
  have hIb := abs_le.mp hI
  have hZb := abs_le.mp hZ
  have hXb := abs_le.mp hX
  have hR1b := abs_le.mp hR1
  have hR2b := abs_le.mp hR2
  intro s
  fin_cases s
  · simp only [List.getD, List.getElem?_cons_zero, Option.getD_some,
      d6SectorProj, d6SectorEpsFactor]; push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, d6SectorProj, d6SectorEpsFactor]; push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, d6SectorProj, d6SectorEpsFactor]; push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, d6SectorProj, d6SectorEpsFactor]; push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, d6SectorProj, d6SectorEpsFactor]; push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def cA  : Fin 6 → ℝ := ![1 / 6,  1 / 6,  1 / 6,  1 / 6,  1 / 6,  1 / 6]
private noncomputable def cB  : Fin 6 → ℝ := ![1 / 6, -1 / 6,  1 / 6, -1 / 6,  1 / 6, -1 / 6]
private noncomputable def cE1 : Fin 6 → ℝ := ![1 / 3,  1 / 6, -1 / 6, -1 / 3, -1 / 6,  1 / 6]
private noncomputable def cE2 : Fin 6 → ℝ := ![1 / 3, -1 / 6, -1 / 6,  1 / 3, -1 / 6, -1 / 6]
private def cD1 : Fin 6 → ℝ := ![0, 1, 0, 0, 0, -1]
private def cD2 : Fin 6 → ℝ := ![0, 0, 1, 0, -1, 0]

private lemma cA_even  : ∀ k : Fin 6, cA (-k) = cA k   := fun k => by fin_cases k <;> norm_num [cA]
private lemma cB_even  : ∀ k : Fin 6, cB (-k) = cB k   := fun k => by fin_cases k <;> norm_num [cB]
private lemma cE1_even : ∀ k : Fin 6, cE1 (-k) = cE1 k := fun k => by fin_cases k <;> norm_num [cE1]
private lemma cE2_even : ∀ k : Fin 6, cE2 (-k) = cE2 k := fun k => by fin_cases k <;> norm_num [cE2]
private lemma cD1_odd  : ∀ k : Fin 6, cD1 (-k) = -cD1 k := fun k => by fin_cases k <;> norm_num [cD1]
private lemma cD2_odd  : ∀ k : Fin 6, cD2 (-k) = -cD2 k := fun k => by fin_cases k <;> norm_num [cD2]

private lemma cA_conv_cA : (fun k : Fin 6 => ∑ i : Fin 6, cA i * cA (k - i)) = cA := by
  funext k; fin_cases k <;> norm_num [cA, Fin.sum_univ_six]

private lemma cB_conv_cB : (fun k : Fin 6 => ∑ i : Fin 6, cB i * cB (k - i)) = cB := by
  funext k; fin_cases k <;> norm_num [cB, Fin.sum_univ_six]

private lemma cE1_conv_cE1 : (fun k : Fin 6 => ∑ i : Fin 6, cE1 i * cE1 (k - i)) = cE1 := by
  funext k; fin_cases k <;> norm_num [cE1, Fin.sum_univ_six]

private lemma cE2_conv_cE2 : (fun k : Fin 6 => ∑ i : Fin 6, cE2 i * cE2 (k - i)) = cE2 := by
  funext k; fin_cases k <;> norm_num [cE2, Fin.sum_univ_six]

private lemma cB_conv_e1 :
    (fun k : Fin 6 => ∑ i : Fin 6, cB i * (![0, 1, 0, 0, 0, 0] : Fin 6 → ℝ) (k - i)) =
    (fun k => -1 * cB k) := by
  funext k; fin_cases k <;> norm_num [cB, Fin.sum_univ_six]

private lemma cD1_sq_conv_cE1 :
    (fun k : Fin 6 => ∑ i : Fin 6, (∑ j : Fin 6, cD1 j * cD1 (i - j)) * cE1 (k - i)) =
    (fun k => -3 * cE1 k) := by
  funext k; fin_cases k <;> norm_num [cD1, cE1, Fin.sum_univ_six]

private lemma cD2_sq_conv_cE2 :
    (fun k : Fin 6 => ∑ i : Fin 6, (∑ j : Fin 6, cD2 j * cD2 (i - j)) * cE2 (k - i)) =
    (fun k => -3 * cE2 k) := by
  funext k; fin_cases k <;> norm_num [cD2, cE2, Fin.sum_univ_six]

private lemma c_sum_I : (fun k : Fin 6 => cA k + cB k + cE1 k + cE2 k) = ![1, 0, 0, 0, 0, 0] := by
  funext k; fin_cases k <;> norm_num [cA, cB, cE1, cE2]

private lemma c_sum_Z : (fun k : Fin 6 => cA k - cB k - cE1 k + cE2 k) = ![0, 0, 0, 1, 0, 0] := by
  funext k; fin_cases k <;> norm_num [cA, cB, cE1, cE2]

private lemma c_sum_R1 :
    (fun k : Fin 6 => cA k - cB k + 1 / 2 * cE1 k - 1 / 2 * cE2 k) = ![0, 1 / 2, 0, 0, 0, 1 / 2] := by
  funext k; fin_cases k <;> norm_num [cA, cB, cE1, cE2]

private lemma c_sum_R2 :
    (fun k : Fin 6 => cA k + cB k - 1 / 2 * cE1 k - 1 / 2 * cE2 k) = ![0, 0, 1 / 2, 0, 1 / 2, 0] := by
  funext k; fin_cases k <;> norm_num [cA, cB, cE1, cE2]

/-! ## Section 7: Top-Level `D_6` Transfer Projections & Split Trace Decompositions -/

private noncomputable def d6U1  (m : ℕ) : Matrix (Word (m + 1)) (Word (m + 1)) ℝ := U_mat (m + 1) rot6
private noncomputable def d6U2  (m : ℕ) : Matrix (Word (m + 1)) (Word (m + 1)) ℝ := U_mat (m + 1) rot6_2
private noncomputable def d6UZ  (m : ℕ) : Matrix (Word (m + 1)) (Word (m + 1)) ℝ := U_mat (m + 1) rotZ
private noncomputable def d6UX  (m : ℕ) : Matrix (Word (m + 1)) (Word (m + 1)) ℝ := U_mat (m + 1) rotX
private noncomputable def d6U12 (m : ℕ) : Matrix (Word (m + 1)) (Word (m + 1)) ℝ := U_mat (m + 1) rot12

private lemma d6U1_sq (m : ℕ) : d6U1 m ^ 2 = d6U2 m := by
  dsimp [d6U1, d6U2]; rw [sq, ← U_mat_mul, rot6_sq]

private lemma d6U1_cube (m : ℕ) : d6U1 m ^ 3 = d6UZ m := by
  calc d6U1 m ^ 3 = d6U1 m * d6U1 m ^ 2 := by rw [pow_succ']
    _ = d6U1 m * d6U2 m := by rw [d6U1_sq m]
    _ = d6UZ m := by dsimp [d6U1, d6U2, d6UZ]; rw [← U_mat_mul, rot6_mul_rot6_2]

private lemma d6U1_4 (m : ℕ) : d6U1 m ^ 4 = (d6U2 m)ᵀ := by
  calc d6U1 m ^ 4 = d6U1 m * d6U1 m ^ 3 := by rw [pow_succ']
    _ = d6U1 m * d6UZ m := by rw [d6U1_cube m]
    _ = (d6U2 m)ᵀ := by dsimp [d6U1, d6U2, d6UZ]; rw [← U_mat_mul, rot6_mul_rotZ, U_mat_transpose]

private lemma d6U1_5 (m : ℕ) : d6U1 m ^ 5 = (d6U1 m)ᵀ := by
  calc d6U1 m ^ 5 = d6U1 m * d6U1 m ^ 4 := by rw [pow_succ']
    _ = d6U1 m * (d6U2 m)ᵀ := by rw [d6U1_4 m]
    _ = (d6U1 m)ᵀ := by
        dsimp [d6U1, d6U2]
        rw [U_mat_transpose, ← U_mat_mul, rot6_mul_rot6_2T, U_mat_transpose]

private lemma d6U1_6 (m : ℕ) : d6U1 m ^ 6 = 1 := by
  calc d6U1 m ^ 6 = d6U1 m * d6U1 m ^ 5 := by rw [pow_succ']
    _ = d6U1 m * (d6U1 m)ᵀ := by rw [d6U1_5 m]
    _ = 1 := U_mat_orth_right _ isAxialRot_rot6.orth_right

private lemma d6U1T (m : ℕ) : (d6U1 m)ᵀ = d6U1 m ^ 5 := (d6U1_5 m).symm

private lemma d6X2 (m : ℕ) : d6UX m * d6UX m = 1 := by
  dsimp [d6UX]; rw [← U_mat_mul, rotX_sq, rotI, U_mat_one]

private lemma d6XT (m : ℕ) : (d6UX m)ᵀ = d6UX m := by
  dsimp [d6UX]; rw [U_mat_transpose, rotX_transpose]

private lemma d6XU1X (m : ℕ) : d6UX m * d6U1 m * d6UX m = d6U1 m ^ 5 := by
  rw [d6U1_5 m]; dsimp [d6UX, d6U1]
  rw [← U_mat_mul, ← U_mat_mul, rotX_mul_rot6_mul_rotX, U_mat_transpose]

private lemma d6U12_U1 (m : ℕ) : d6U12 m * d6U1 m = d6U1 m * d6U12 m := by
  dsimp [d6U12, d6U1]; rw [← U_mat_mul, ← U_mat_mul, rot12_mul_rot6]

private lemma d6U12_orth_right (m : ℕ) : d6U12 m * (d6U12 m)ᵀ = 1 :=
  U_mat_orth_right _ isAxialRot_rot12.orth_right

private lemma d6U12_orth_left (m : ℕ) : (d6U12 m)ᵀ * d6U12 m = 1 :=
  U_mat_orth_left _ isAxialRot_rot12.orth_left

private lemma d6U12_X (m : ℕ) : d6U12 m * d6UX m * (d6U12 m)ᵀ = d6U1 m * d6UX m := by
  dsimp [d6U12, d6UX, d6U1]
  rw [U_mat_transpose, ← U_mat_mul, ← U_mat_mul, rot12_mul_rotX_mul_rot12T, U_mat_mul]

private lemma d6KU1 (D a b : ℝ) (m : ℕ) : d6U1 m * K_mat (m + 1) D a b = K_mat (m + 1) D a b * d6U1 m :=
  K_mat_comm_U _ D a b isAxialRot_rot6.toIsSpin1Rot (diagExp3_conj_axial isAxialRot_rot6 _ D a)

private lemma d6KX (D a b : ℝ) (m : ℕ) : d6UX m * K_mat (m + 1) D a b = K_mat (m + 1) D a b * d6UX m :=
  K_mat_comm_U _ D a b isAxialRot_rotX.toIsSpin1Rot (diagExp3_conj_axial isAxialRot_rotX _ D a)

private lemma d6KU12 (D a b : ℝ) (m : ℕ) : d6U12 m * K_mat (m + 1) D a b = K_mat (m + 1) D a b * d6U12 m :=
  K_mat_comm_U _ D a b isAxialRot_rot12.toIsSpin1Rot (diagExp3_conj_axial isAxialRot_rot12 _ D a)

private noncomputable def d6QA  (m : ℕ) := poly6 (d6U1 m) cA
private noncomputable def d6QB  (m : ℕ) := poly6 (d6U1 m) cB
private noncomputable def d6QE1 (m : ℕ) := poly6 (d6U1 m) cE1
private noncomputable def d6QE2 (m : ℕ) := poly6 (d6U1 m) cE2
private noncomputable def d6Xp  (m : ℕ) : Matrix (Word (m + 1)) (Word (m + 1)) ℝ := (1 / 2 : ℝ) • (1 + d6UX m)
private noncomputable def d6Xm  (m : ℕ) : Matrix (Word (m + 1)) (Word (m + 1)) ℝ := (1 / 2 : ℝ) • (1 - d6UX m)

private noncomputable def d6PA1  (m : ℕ) := d6QA m * d6Xp m
private noncomputable def d6PA2  (m : ℕ) := d6QA m * d6Xm m
private noncomputable def d6PB1  (m : ℕ) := d6QB m * d6Xp m
private noncomputable def d6PB2  (m : ℕ) := d6QB m * d6Xm m
private noncomputable def d6PE1p (m : ℕ) := d6QE1 m * d6Xp m
private noncomputable def d6PE1m (m : ℕ) := d6QE1 m * d6Xm m
private noncomputable def d6PE2p (m : ℕ) := d6QE2 m * d6Xp m
private noncomputable def d6PE2m (m : ℕ) := d6QE2 m * d6Xm m

private noncomputable def d6P (m : ℕ) : Fin 5 → Matrix (Word (m + 1)) (Word (m + 1)) ℝ
  | ⟨0, _⟩ => d6PA1 m
  | ⟨1, _⟩ => d6PA2 m
  | ⟨2, _⟩ => d6PB1 m
  | ⟨3, _⟩ => d6PE1p m
  | ⟨4, _⟩ => d6PE2p m

private lemma d6Q_symm (c : Fin 6 → ℝ) (hc : ∀ k : Fin 6, c (-k) = c k) (m : ℕ) :
    (poly6 (d6U1 m) c)ᵀ = poly6 (d6U1 m) c := by
  rw [poly6_transpose (d6U1_6 m) (d6U1T m)]; congr 1; funext k; exact hc k

private lemma d6Q_X (c : Fin 6 → ℝ) (hc : ∀ k : Fin 6, c (-k) = c k) (m : ℕ) :
    d6UX m * poly6 (d6U1 m) c = poly6 (d6U1 m) c * d6UX m := by
  rw [poly6_conj_X (d6U1_6 m) (d6X2 m) (d6XU1X m)]; congr 2; funext k; exact hc k

private lemma d6Q_Xp (c : Fin 6 → ℝ) (hc : ∀ k : Fin 6, c (-k) = c k) (m : ℕ) :
    poly6 (d6U1 m) c * d6Xp m = d6Xp m * poly6 (d6U1 m) c := by
  dsimp [d6Xp]; rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, d6Q_X c hc m]

private lemma d6Q_Xm (c : Fin 6 → ℝ) (hc : ∀ k : Fin 6, c (-k) = c k) (m : ℕ) :
    poly6 (d6U1 m) c * d6Xm m = d6Xm m * poly6 (d6U1 m) c := by
  dsimp [d6Xm]; rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, d6Q_X c hc m]

private lemma d6Xp_symm (m : ℕ) : (d6Xp m)ᵀ = d6Xp m := by
  dsimp [d6Xp]; simp only [Matrix.transpose_add, Matrix.transpose_one, d6XT]

private lemma d6Xm_symm (m : ℕ) : (d6Xm m)ᵀ = d6Xm m := by
  dsimp [d6Xm]; simp only [Matrix.transpose_sub, Matrix.transpose_one, d6XT]

private lemma d6Xp_idem (m : ℕ) : d6Xp m * d6Xp m = d6Xp m := by
  dsimp [d6Xp]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, d6X2]
  ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

private lemma d6Xm_idem (m : ℕ) : d6Xm m * d6Xm m = d6Xm m := by
  dsimp [d6Xm]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, d6X2]
  ext x y; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring

private lemma d6Xp_K (D a b : ℝ) (m : ℕ) :
    d6Xp m * K_mat (m + 1) D a b = K_mat (m + 1) D a b * d6Xp m := by
  dsimp [d6Xp]; rw [Matrix.smul_mul, Matrix.mul_smul]; congr 1
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, d6KX]

private lemma d6Xm_K (D a b : ℝ) (m : ℕ) :
    d6Xm m * K_mat (m + 1) D a b = K_mat (m + 1) D a b * d6Xm m := by
  dsimp [d6Xm]; rw [Matrix.smul_mul, Matrix.mul_smul]; congr 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, d6KX]

private lemma d6P_build (D a b : ℝ) (c : Fin 6 → ℝ) (heven : ∀ k, c (-k) = c k)
    (hidem : ∀ m, poly6 (d6U1 m) c * poly6 (d6U1 m) c = poly6 (d6U1 m) c)
    (Xpm : ∀ m, Matrix (Word (m + 1)) (Word (m + 1)) ℝ)
    (hXpm_s : ∀ m, (Xpm m)ᵀ = Xpm m) (hXpm_i : ∀ m, Xpm m * Xpm m = Xpm m)
    (hQX : ∀ m, poly6 (d6U1 m) c * Xpm m = Xpm m * poly6 (d6U1 m) c)
    (hXK : ∀ m, Xpm m * K_mat (m + 1) D a b = K_mat (m + 1) D a b * Xpm m) (m : ℕ) :
    (poly6 (d6U1 m) c * Xpm m)ᵀ = poly6 (d6U1 m) c * Xpm m ∧
    (poly6 (d6U1 m) c * Xpm m) * (poly6 (d6U1 m) c * Xpm m) = poly6 (d6U1 m) c * Xpm m ∧
    (poly6 (d6U1 m) c * Xpm m) * K_mat (m + 1) D a b =
      K_mat (m + 1) D a b * (poly6 (d6U1 m) c * Xpm m) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, hXpm_s, d6Q_symm c heven m, hQX m]
  · calc (poly6 (d6U1 m) c * Xpm m) * (poly6 (d6U1 m) c * Xpm m)
        = poly6 (d6U1 m) c * (Xpm m * poly6 (d6U1 m) c) * Xpm m := by simp only [Matrix.mul_assoc]
      _ = (poly6 (d6U1 m) c * poly6 (d6U1 m) c) * (Xpm m * Xpm m) := by
          rw [← hQX m]; simp only [Matrix.mul_assoc]
      _ = poly6 (d6U1 m) c * Xpm m := by rw [hidem m, hXpm_i m]
  · have hQK : poly6 (d6U1 m) c * K_mat (m + 1) D a b = K_mat (m + 1) D a b * poly6 (d6U1 m) c :=
      (poly6_comm_mat (d6KU1 D a b m).symm c).symm
    calc (poly6 (d6U1 m) c * Xpm m) * K_mat (m + 1) D a b
        = poly6 (d6U1 m) c * (Xpm m * K_mat (m + 1) D a b) := Matrix.mul_assoc _ _ _
      _ = poly6 (d6U1 m) c * (K_mat (m + 1) D a b * Xpm m) := by rw [hXK m]
      _ = (poly6 (d6U1 m) c * K_mat (m + 1) D a b) * Xpm m := (Matrix.mul_assoc _ _ _).symm
      _ = (K_mat (m + 1) D a b * poly6 (d6U1 m) c) * Xpm m := by rw [hQK]
      _ = K_mat (m + 1) D a b * (poly6 (d6U1 m) c * Xpm m) := Matrix.mul_assoc _ _ _

private lemma d6P_props (D a b : ℝ) (m : ℕ) (s : Fin 5) :
    (d6P m s)ᵀ = d6P m s ∧ d6P m s * d6P m s = d6P m s ∧
    d6P m s * K_mat (m + 1) D a b = K_mat (m + 1) D a b * d6P m s := by
  fin_cases s
  · exact d6P_build D a b cA cA_even (fun m => by rw [poly6_mul (d6U1_6 m), cA_conv_cA])
      d6Xp d6Xp_symm d6Xp_idem (d6Q_Xp cA cA_even) (d6Xp_K D a b) m
  · exact d6P_build D a b cA cA_even (fun m => by rw [poly6_mul (d6U1_6 m), cA_conv_cA])
      d6Xm d6Xm_symm d6Xm_idem (d6Q_Xm cA cA_even) (d6Xm_K D a b) m
  · exact d6P_build D a b cB cB_even (fun m => by rw [poly6_mul (d6U1_6 m), cB_conv_cB])
      d6Xp d6Xp_symm d6Xp_idem (d6Q_Xp cB cB_even) (d6Xp_K D a b) m
  · exact d6P_build D a b cE1 cE1_even (fun m => by rw [poly6_mul (d6U1_6 m), cE1_conv_cE1])
      d6Xp d6Xp_symm d6Xp_idem (d6Q_Xp cE1 cE1_even) (d6Xp_K D a b) m
  · exact d6P_build D a b cE2 cE2_even (fun m => by rw [poly6_mul (d6U1_6 m), cE2_conv_cE2])
      d6Xp d6Xp_symm d6Xp_idem (d6Q_Xp cE2 cE2_even) (d6Xp_K D a b) m

private lemma d6_tr_B (D a b : ℝ) (m n : ℕ) :
    Matrix.trace (d6PB2 m * (K_mat (m + 1) D a b) ^ n) =
    Matrix.trace (d6PB1 m * (K_mat (m + 1) D a b) ^ n) := by
  have hQB_U1 : d6QB m * d6U1 m = -d6QB m := by
    have h1 : d6U1 m = poly6 (d6U1 m) ![0, 1, 0, 0, 0, 0] := by
      unfold poly6; simp [Fin.sum_univ_six]
    have hneg : -d6QB m = poly6 (d6U1 m) (fun k => -1 * cB k) := by
      dsimp [d6QB]; rw [← neg_one_smul ℝ, poly6_smul]
    rw [hneg]; dsimp [d6QB]
    conv_lhs => arg 2; rw [h1]
    rw [poly6_mul (d6U1_6 m), cB_conv_e1]
  have hU12_QB : d6U12 m * d6QB m = d6QB m * d6U12 m := poly6_comm_mat (d6U12_U1 m) cB
  have hconj_B : d6U12 m * d6PB1 m * (d6U12 m)ᵀ = d6PB2 m := by
    dsimp [d6PB1, d6PB2, d6Xp, d6Xm]
    calc d6U12 m * (d6QB m * ((1 / 2 : ℝ) • (1 + d6UX m))) * (d6U12 m)ᵀ
        = (1 / 2 : ℝ) • ((d6U12 m * d6QB m) * (1 + d6UX m) * (d6U12 m)ᵀ) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (1 / 2 : ℝ) • (d6QB m * (d6U12 m * (1 + d6UX m) * (d6U12 m)ᵀ)) := by
            rw [hU12_QB]; simp only [Matrix.mul_assoc]
      _ = (1 / 2 : ℝ) • (d6QB m * (1 + d6U1 m * d6UX m)) := by
            have hmid : d6U12 m * (1 + d6UX m) * (d6U12 m)ᵀ = 1 + d6U1 m * d6UX m := by
              rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, d6U12_orth_right m, d6U12_X m]
            rw [hmid]
      _ = (1 / 2 : ℝ) • (d6QB m + (d6QB m * d6U1 m) * d6UX m) := by
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
      _ = (1 / 2 : ℝ) • (d6QB m * (1 - d6UX m)) := by
            rw [hQB_U1, Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_one]; abel
      _ = d6QB m * ((1 / 2 : ℝ) • (1 - d6UX m)) := (Matrix.mul_smul _ _ _).symm
  have hU12_Kn : (d6U12 m)ᵀ * (K_mat (m + 1) D a b) ^ n * d6U12 m = (K_mat (m + 1) D a b) ^ n := by
    have hcomm : d6U12 m * (K_mat (m + 1) D a b) ^ n = (K_mat (m + 1) D a b) ^ n * d6U12 m :=
      (Commute.pow_right (d6KU12 D a b m) n).eq
    calc (d6U12 m)ᵀ * (K_mat (m + 1) D a b) ^ n * d6U12 m
        = (d6U12 m)ᵀ * (d6U12 m * (K_mat (m + 1) D a b) ^ n) := by rw [Matrix.mul_assoc, ← hcomm]
      _ = ((d6U12 m)ᵀ * d6U12 m) * (K_mat (m + 1) D a b) ^ n := (Matrix.mul_assoc _ _ _).symm
      _ = (K_mat (m + 1) D a b) ^ n := by rw [d6U12_orth_left m, Matrix.one_mul]
  calc Matrix.trace (d6PB2 m * (K_mat (m + 1) D a b) ^ n)
      = Matrix.trace ((d6U12 m * d6PB1 m * (d6U12 m)ᵀ) * (K_mat (m + 1) D a b) ^ n) := by rw [hconj_B]
    _ = Matrix.trace ((d6PB1 m * (d6U12 m)ᵀ * (K_mat (m + 1) D a b) ^ n) * d6U12 m) := by
        have : d6U12 m * d6PB1 m * (d6U12 m)ᵀ * (K_mat (m + 1) D a b) ^ n =
            d6U12 m * (d6PB1 m * (d6U12 m)ᵀ * (K_mat (m + 1) D a b) ^ n) := by simp only [Matrix.mul_assoc]
        rw [this, Matrix.trace_mul_comm]
    _ = Matrix.trace (d6PB1 m * ((d6U12 m)ᵀ * (K_mat (m + 1) D a b) ^ n * d6U12 m)) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace (d6PB1 m * (K_mat (m + 1) D a b) ^ n) := by rw [hU12_Kn]

private lemma d6_tr_E1 (D a b : ℝ) (m n : ℕ) :
    Matrix.trace (d6PE1m m * (K_mat (m + 1) D a b) ^ n) =
    Matrix.trace (d6PE1p m * (K_mat (m + 1) D a b) ^ n) :=
  poly6_trace_E_pair (d6U1_6 m) (d6X2 m) (d6XU1X m) (d6KU1 D a b m) cE1 cD1 cE1_even cD1_odd (by
    rw [poly6_mul (d6U1_6 m), poly6_mul (d6U1_6 m), poly6_smul, cD1_sq_conv_cE1]) n

private lemma d6_tr_E2 (D a b : ℝ) (m n : ℕ) :
    Matrix.trace (d6PE2m m * (K_mat (m + 1) D a b) ^ n) =
    Matrix.trace (d6PE2p m * (K_mat (m + 1) D a b) ^ n) :=
  poly6_trace_E_pair (d6U1_6 m) (d6X2 m) (d6XU1X m) (d6KU1 D a b m) cE2 cD2 cE2_even cD2_odd (by
    rw [poly6_mul (d6U1_6 m), poly6_mul (d6U1_6 m), poly6_smul, cD2_sq_conv_cE2]) n

private lemma d6XpXm_add (m : ℕ) : d6Xp m + d6Xm m = 1 := by
  dsimp [d6Xp, d6Xm]; rw [← smul_add]; ext x y; simp only [Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]; ring

private lemma d6XpXm_sub (m : ℕ) : d6Xp m - d6Xm m = d6UX m := by
  dsimp [d6Xp, d6Xm]; rw [← smul_sub]; ext x y; simp only [Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]; ring

private lemma d6Q_sum_I (m : ℕ) : d6QA m + d6QB m + d6QE1 m + d6QE2 m = 1 := by
  dsimp [d6QA, d6QB, d6QE1, d6QE2]; rw [poly6_add, poly6_add, poly6_add, c_sum_I]
  unfold poly6; simp [Fin.sum_univ_six]

private lemma d6Q_sum_Z (m : ℕ) : d6QA m - d6QB m - d6QE1 m + d6QE2 m = d6UZ m := by
  dsimp [d6QA, d6QB, d6QE1, d6QE2]; rw [poly6_sub, poly6_sub, poly6_add, c_sum_Z]
  unfold poly6; simp [Fin.sum_univ_six, d6U1_cube m]

private lemma d6Q_sum_R1 (m : ℕ) :
    d6QA m - d6QB m + (1 / 2 : ℝ) • d6QE1 m - (1 / 2 : ℝ) • d6QE2 m =
    (1 / 2 : ℝ) • (d6U1 m + (d6U1 m)ᵀ) := by
  dsimp [d6QA, d6QB, d6QE1, d6QE2]
  rw [poly6_smul, poly6_smul, poly6_sub, poly6_add, poly6_sub, c_sum_R1]
  unfold poly6; simp [Fin.sum_univ_six, d6U1T m, smul_add]

private lemma d6Q_sum_R2 (m : ℕ) :
    d6QA m + d6QB m - (1 / 2 : ℝ) • d6QE1 m - (1 / 2 : ℝ) • d6QE2 m =
    (1 / 2 : ℝ) • (d6U2 m + (d6U2 m)ᵀ) := by
  dsimp [d6QA, d6QB, d6QE1, d6QE2]
  rw [poly6_smul, poly6_smul, poly6_add, poly6_sub, poly6_sub, c_sum_R2]
  unfold poly6; simp [Fin.sum_univ_six, d6U1_sq m, d6U1_4 m, smul_add]

private lemma d6_tr_sym (D a b : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) (m n : ℕ) :
    Matrix.trace ((U_mat (m + 1) g)ᵀ * (K_mat (m + 1) D a b) ^ n) =
    Matrix.trace (U_mat (m + 1) g * (K_mat (m + 1) D a b) ^ n) := by
  have hKnT : ((K_mat (m + 1) D a b) ^ n)ᵀ = (K_mat (m + 1) D a b) ^ n := by
    rw [Matrix.transpose_pow, K_mat_transpose]
  calc Matrix.trace ((U_mat (m + 1) g)ᵀ * (K_mat (m + 1) D a b) ^ n)
      = Matrix.trace (((U_mat (m + 1) g)ᵀ * (K_mat (m + 1) D a b) ^ n)ᵀ) := (Matrix.trace_transpose _).symm
    _ = Matrix.trace ((K_mat (m + 1) D a b) ^ n * U_mat (m + 1) g) := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, hKnT]
    _ = Matrix.trace (U_mat (m + 1) g * (K_mat (m + 1) D a b) ^ n) := Matrix.trace_mul_comm _ _

private lemma d6_Ksec_herm (D a b : ℝ) (m : ℕ) (s : Fin 5) :
    (d6P m s * K_mat (m + 1) D a b).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.transpose_mul, K_mat_transpose, (d6P_props D a b m s).1, (d6P_props D a b m s).2.2]

private noncomputable def d6Eigs (D a b : ℝ) (m : ℕ) (s : Fin 5) : Word (m + 1) → ℝ :=
  (d6_Ksec_herm D a b m s).eigenvalues

private lemma d6_eigs_pow (D a b : ℝ) (m : ℕ) (s : Fin 5) (n : ℕ) (hn : 1 ≤ n) :
    ∑ i : Word (m + 1), (d6Eigs D a b m s i) ^ n =
    Matrix.trace (d6P m s * (K_mat (m + 1) D a b) ^ n) := by
  unfold d6Eigs
  rw [← trace_pow_eq_sum_eigenvalues (d6P m s * K_mat (m + 1) D a b) (d6_Ksec_herm D a b m s) n]
  have hcomm : Commute (d6P m s) (K_mat (m + 1) D a b) := (d6P_props D a b m s).2.2
  rw [hcomm.mul_pow]
  have hPn : (d6P m s) ^ n = d6P m s := by
    cases n with
    | zero => omega
    | succ k =>
      clear hn
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, (d6P_props D a b m s).2.1]
  rw [hPn]

private lemma d6_l2_bound (D a : ℝ) {b : ℝ} (hb : 0 < b) (m : ℕ) (s : Fin 5) :
    ∑ i : Word (m + 1), (d6Eigs D a b m s i) ^ 2 ≤ 9 * Real.exp (2 * b * (|D| + |a| + 3)) := by
  unfold d6Eigs
  rw [← trace_pow_eq_sum_eigenvalues (d6P m s * K_mat (m + 1) D a b) (d6_Ksec_herm D a b m s) 2]
  have hPKP : d6P m s * K_mat (m + 1) D a b = d6P m s * K_mat (m + 1) D a b * d6P m s := by
    rw [Matrix.mul_assoc, ← (d6P_props D a b m s).2.2, ← Matrix.mul_assoc, (d6P_props D a b m s).2.1]
  rw [hPKP]
  have h1 := trace_proj_sq_le (K_mat_transpose (m + 1) D a b) (d6P_props D a b m s).1
    (d6P_props D a b m s).2.1 (d6P_props D a b m s).2.2
  exact h1.trans (K_mat_hilbert_schmidt_le (Nat.succ_pos m) D a hb)

private lemma d6_dec_I (D a b : ℝ) (m n : ℕ) (hn : 1 ≤ n) :
    Matrix.trace ((K_mat (m + 1) D a b) ^ n * U_mat (m + 1) rotI) =
      (∑ i, d6Eigs D a b m 0 i ^ n) + (∑ i, d6Eigs D a b m 1 i ^ n) +
      2 * (∑ i, d6Eigs D a b m 2 i ^ n) + 2 * (∑ i, d6Eigs D a b m 3 i ^ n) +
      2 * (∑ i, d6Eigs D a b m 4 i ^ n) := by
  rw [d6_eigs_pow D a b m 0 n hn, d6_eigs_pow D a b m 1 n hn, d6_eigs_pow D a b m 2 n hn,
    d6_eigs_pow D a b m 3 n hn, d6_eigs_pow D a b m 4 n hn]
  have hsum : d6PA1 m + d6PA2 m + d6PB1 m + d6PB2 m + d6PE1p m + d6PE1m m + d6PE2p m + d6PE2m m = 1 := by
    dsimp [d6PA1, d6PA2, d6PB1, d6PB2, d6PE1p, d6PE1m, d6PE2p, d6PE2m]
    calc d6QA m * d6Xp m + d6QA m * d6Xm m + d6QB m * d6Xp m + d6QB m * d6Xm m +
            d6QE1 m * d6Xp m + d6QE1 m * d6Xm m + d6QE2 m * d6Xp m + d6QE2 m * d6Xm m
        = (d6QA m + d6QB m + d6QE1 m + d6QE2 m) * (d6Xp m + d6Xm m) := by
            simp only [Matrix.add_mul, Matrix.mul_add]; abel
      _ = 1 := by rw [d6Q_sum_I m, d6XpXm_add m, Matrix.one_mul]
  conv_lhs => rw [rotI, U_mat_one, Matrix.mul_one, ← Matrix.one_mul ((K_mat (m + 1) D a b) ^ n), ← hsum]
  simp only [Matrix.add_mul, Matrix.trace_add, d6P]
  linarith [d6_tr_B D a b m n, d6_tr_E1 D a b m n, d6_tr_E2 D a b m n]

private lemma d6_dec_Z (D a b : ℝ) (m n : ℕ) (hn : 1 ≤ n) :
    Matrix.trace ((K_mat (m + 1) D a b) ^ n * U_mat (m + 1) rotZ) =
      (∑ i, d6Eigs D a b m 0 i ^ n) + (∑ i, d6Eigs D a b m 1 i ^ n) -
      2 * (∑ i, d6Eigs D a b m 2 i ^ n) - 2 * (∑ i, d6Eigs D a b m 3 i ^ n) +
      2 * (∑ i, d6Eigs D a b m 4 i ^ n) := by
  rw [d6_eigs_pow D a b m 0 n hn, d6_eigs_pow D a b m 1 n hn, d6_eigs_pow D a b m 2 n hn,
    d6_eigs_pow D a b m 3 n hn, d6_eigs_pow D a b m 4 n hn]
  have hsum : d6PA1 m + d6PA2 m - d6PB1 m - d6PB2 m - d6PE1p m - d6PE1m m + d6PE2p m + d6PE2m m = d6UZ m := by
    dsimp [d6PA1, d6PA2, d6PB1, d6PB2, d6PE1p, d6PE1m, d6PE2p, d6PE2m]
    calc d6QA m * d6Xp m + d6QA m * d6Xm m - d6QB m * d6Xp m - d6QB m * d6Xm m -
            d6QE1 m * d6Xp m - d6QE1 m * d6Xm m + d6QE2 m * d6Xp m + d6QE2 m * d6Xm m
        = (d6QA m - d6QB m - d6QE1 m + d6QE2 m) * (d6Xp m + d6Xm m) := by
            simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add]; abel
      _ = d6UZ m := by rw [d6Q_sum_Z m, d6XpXm_add m, Matrix.mul_one]
  change Matrix.trace ((K_mat (m + 1) D a b) ^ n * d6UZ m) = _
  rw [Matrix.trace_mul_comm, ← hsum]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub, d6P]
  linarith [d6_tr_B D a b m n, d6_tr_E1 D a b m n, d6_tr_E2 D a b m n]

private lemma d6_dec_X (D a b : ℝ) (m n : ℕ) (hn : 1 ≤ n) :
    Matrix.trace ((K_mat (m + 1) D a b) ^ n * U_mat (m + 1) rotX) =
      (∑ i, d6Eigs D a b m 0 i ^ n) - (∑ i, d6Eigs D a b m 1 i ^ n) := by
  rw [d6_eigs_pow D a b m 0 n hn, d6_eigs_pow D a b m 1 n hn]
  have hsum : d6PA1 m - d6PA2 m + d6PB1 m - d6PB2 m + d6PE1p m - d6PE1m m + d6PE2p m - d6PE2m m = d6UX m := by
    dsimp [d6PA1, d6PA2, d6PB1, d6PB2, d6PE1p, d6PE1m, d6PE2p, d6PE2m]
    calc d6QA m * d6Xp m - d6QA m * d6Xm m + d6QB m * d6Xp m - d6QB m * d6Xm m +
            d6QE1 m * d6Xp m - d6QE1 m * d6Xm m + d6QE2 m * d6Xp m - d6QE2 m * d6Xm m
        = (d6QA m + d6QB m + d6QE1 m + d6QE2 m) * (d6Xp m - d6Xm m) := by
            simp only [Matrix.add_mul, Matrix.mul_sub]; abel
      _ = d6UX m := by rw [d6Q_sum_I m, d6XpXm_sub m, Matrix.one_mul]
  change Matrix.trace ((K_mat (m + 1) D a b) ^ n * d6UX m) = _
  rw [Matrix.trace_mul_comm, ← hsum]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub, d6P]
  linarith [d6_tr_B D a b m n, d6_tr_E1 D a b m n, d6_tr_E2 D a b m n]

private lemma d6_dec_R1 (D a b : ℝ) (m n : ℕ) (hn : 1 ≤ n) :
    Matrix.trace ((K_mat (m + 1) D a b) ^ n * U_mat (m + 1) rot6) =
      (∑ i, d6Eigs D a b m 0 i ^ n) + (∑ i, d6Eigs D a b m 1 i ^ n) -
      2 * (∑ i, d6Eigs D a b m 2 i ^ n) + (∑ i, d6Eigs D a b m 3 i ^ n) -
      (∑ i, d6Eigs D a b m 4 i ^ n) := by
  rw [d6_eigs_pow D a b m 0 n hn, d6_eigs_pow D a b m 1 n hn, d6_eigs_pow D a b m 2 n hn,
    d6_eigs_pow D a b m 3 n hn, d6_eigs_pow D a b m 4 n hn]
  have hsum : d6PA1 m + d6PA2 m - d6PB1 m - d6PB2 m + (1 / 2 : ℝ) • (d6PE1p m + d6PE1m m) -
      (1 / 2 : ℝ) • (d6PE2p m + d6PE2m m) = (1 / 2 : ℝ) • (d6U1 m + (d6U1 m)ᵀ) := by
    dsimp [d6PA1, d6PA2, d6PB1, d6PB2, d6PE1p, d6PE1m, d6PE2p, d6PE2m]
    calc d6QA m * d6Xp m + d6QA m * d6Xm m - d6QB m * d6Xp m - d6QB m * d6Xm m +
            (1 / 2 : ℝ) • (d6QE1 m * d6Xp m + d6QE1 m * d6Xm m) -
            (1 / 2 : ℝ) • (d6QE2 m * d6Xp m + d6QE2 m * d6Xm m)
        = (d6QA m - d6QB m + (1 / 2 : ℝ) • d6QE1 m - (1 / 2 : ℝ) • d6QE2 m) * (d6Xp m + d6Xm m) := by
            simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, smul_add]; abel
      _ = (1 / 2 : ℝ) • (d6U1 m + (d6U1 m)ᵀ) := by rw [d6Q_sum_R1 m, d6XpXm_add m, Matrix.mul_one]
  have htr_avg : Matrix.trace ((K_mat (m + 1) D a b) ^ n * d6U1 m) =
      Matrix.trace (((1 / 2 : ℝ) • (d6U1 m + (d6U1 m)ᵀ)) * (K_mat (m + 1) D a b) ^ n) := by
    dsimp [d6U1]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
      d6_tr_sym D a b rot6 m n, Matrix.trace_mul_comm]; ring
  change Matrix.trace ((K_mat (m + 1) D a b) ^ n * d6U1 m) = _
  rw [htr_avg, ← hsum]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, d6P]
  linarith [d6_tr_B D a b m n, d6_tr_E1 D a b m n, d6_tr_E2 D a b m n]

private lemma d6_dec_R2 (D a b : ℝ) (m n : ℕ) (hn : 1 ≤ n) :
    Matrix.trace ((K_mat (m + 1) D a b) ^ n * U_mat (m + 1) rot6_2) =
      (∑ i, d6Eigs D a b m 0 i ^ n) + (∑ i, d6Eigs D a b m 1 i ^ n) +
      2 * (∑ i, d6Eigs D a b m 2 i ^ n) - (∑ i, d6Eigs D a b m 3 i ^ n) -
      (∑ i, d6Eigs D a b m 4 i ^ n) := by
  rw [d6_eigs_pow D a b m 0 n hn, d6_eigs_pow D a b m 1 n hn, d6_eigs_pow D a b m 2 n hn,
    d6_eigs_pow D a b m 3 n hn, d6_eigs_pow D a b m 4 n hn]
  have hsum : d6PA1 m + d6PA2 m + d6PB1 m + d6PB2 m - (1 / 2 : ℝ) • (d6PE1p m + d6PE1m m) -
      (1 / 2 : ℝ) • (d6PE2p m + d6PE2m m) = (1 / 2 : ℝ) • (d6U2 m + (d6U2 m)ᵀ) := by
    dsimp [d6PA1, d6PA2, d6PB1, d6PB2, d6PE1p, d6PE1m, d6PE2p, d6PE2m]
    calc d6QA m * d6Xp m + d6QA m * d6Xm m + d6QB m * d6Xp m + d6QB m * d6Xm m -
            (1 / 2 : ℝ) • (d6QE1 m * d6Xp m + d6QE1 m * d6Xm m) -
            (1 / 2 : ℝ) • (d6QE2 m * d6Xp m + d6QE2 m * d6Xm m)
        = (d6QA m + d6QB m - (1 / 2 : ℝ) • d6QE1 m - (1 / 2 : ℝ) • d6QE2 m) * (d6Xp m + d6Xm m) := by
            simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, smul_add]; abel
      _ = (1 / 2 : ℝ) • (d6U2 m + (d6U2 m)ᵀ) := by rw [d6Q_sum_R2 m, d6XpXm_add m, Matrix.mul_one]
  have htr_avg : Matrix.trace ((K_mat (m + 1) D a b) ^ n * d6U2 m) =
      Matrix.trace (((1 / 2 : ℝ) • (d6U2 m + (d6U2 m)ᵀ)) * (K_mat (m + 1) D a b) ^ n) := by
    dsimp [d6U2]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
      d6_tr_sym D a b rot6_2 m n, Matrix.trace_mul_comm]; ring
  change Matrix.trace ((K_mat (m + 1) D a b) ^ n * d6U2 m) = _
  rw [htr_avg, ← hsum]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, d6P]
  linarith [d6_tr_B D a b m n, d6_tr_E1 D a b m n, d6_tr_E2 D a b m n]

/-- **Spin-1 `D_6` 5-Sector Simultaneous Compactness Theorem (`RS9-1431`)**:
for any anisotropy `D : ℝ`, shift `a : ℝ`, and `b > 0`, constructs five real eigenvalue families
`lam : Fin 5 → ℕ → ℝ` (ordered `[0: A1, 1: A2, 2: B, 3: E1, 4: E2]`) with absolutely summable
`n`-th powers for all `n ≥ 4`, simultaneously reproducing all 5 twisted physical partition functions
`Z_spin1 n hn D a g b` for `g ∈ {rotI, rotZ, rotX, rot6, rot6_2}` and EVERY `n ≥ 4` (even and odd!). -/
theorem spin1_D6_sector_moments (D a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ lam : Fin 5 → ℕ → ℝ,
      (∀ s : Fin 5, ∀ n : ℕ, 4 ≤ n → Summable (fun i => |lam s i| ^ n)) ∧
      (∀ n : ℕ, ∀ hn : 4 ≤ n,
        Z_spin1 n (by omega) D a rotI b =
          (∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) + 2 * (∑' i, lam 2 i ^ n) +
          2 * (∑' i, lam 3 i ^ n) + 2 * (∑' i, lam 4 i ^ n)) ∧
      (∀ n : ℕ, ∀ hn : 4 ≤ n,
        Z_spin1 n (by omega) D a rotZ b =
          (∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) - 2 * (∑' i, lam 2 i ^ n) -
          2 * (∑' i, lam 3 i ^ n) + 2 * (∑' i, lam 4 i ^ n)) ∧
      (∀ n : ℕ, ∀ hn : 4 ≤ n,
        Z_spin1 n (by omega) D a rotX b =
          (∑' i, lam 0 i ^ n) - (∑' i, lam 1 i ^ n)) ∧
      (∀ n : ℕ, ∀ hn : 4 ≤ n,
        Z_spin1 n (by omega) D a rot6 b =
          (∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) - 2 * (∑' i, lam 2 i ^ n) +
          (∑' i, lam 3 i ^ n) - (∑' i, lam 4 i ^ n)) ∧
      (∀ n : ℕ, ∀ hn : 4 ≤ n,
        Z_spin1 n (by omega) D a rot6_2 b =
          (∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) + 2 * (∑' i, lam 2 i ^ n) -
          (∑' i, lam 3 i ^ n) - (∑' i, lam 4 i ^ n)) := by
  rcases l2_seq_compact_moments (d6Eigs D a b) (by positivity) (d6_l2_bound D a hb) with
    ⟨φ, lam, hφ_mono, hlam_summ, hlam_lim⟩
  have hφ_atTop : Tendsto (fun j => φ j + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop
  refine ⟨lam, fun s n hn => hlam_summ s n (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hL := (tendsto_trace_K_pow_mul_U (by omega : 3 ≤ n) D a hb isAxialRot_rotI.toIsSpin1Rot).comp hφ_atTop
    have hR : Tendsto (fun j => Matrix.trace ((K_mat (φ j + 1) D a b) ^ n * U_mat (φ j + 1) rotI)) atTop
        (nhds ((∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) + 2 * (∑' i, lam 2 i ^ n) +
          2 * (∑' i, lam 3 i ^ n) + 2 * (∑' i, lam 4 i ^ n))) := by
      simp_rw [d6_dec_I D a b _ n (by omega)]
      exact (((((hlam_lim 0 n (by omega)).add (hlam_lim 1 n (by omega))).add
        ((hlam_lim 2 n (by omega)).const_mul 2)).add ((hlam_lim 3 n (by omega)).const_mul 2)).add
        ((hlam_lim 4 n (by omega)).const_mul 2))
    exact tendsto_nhds_unique hL hR
  · intro n hn
    have hL := (tendsto_trace_K_pow_mul_U (by omega : 3 ≤ n) D a hb isAxialRot_rotZ.toIsSpin1Rot).comp hφ_atTop
    have hR : Tendsto (fun j => Matrix.trace ((K_mat (φ j + 1) D a b) ^ n * U_mat (φ j + 1) rotZ)) atTop
        (nhds ((∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) - 2 * (∑' i, lam 2 i ^ n) -
          2 * (∑' i, lam 3 i ^ n) + 2 * (∑' i, lam 4 i ^ n))) := by
      simp_rw [d6_dec_Z D a b _ n (by omega)]
      exact (((((hlam_lim 0 n (by omega)).add (hlam_lim 1 n (by omega))).sub
        ((hlam_lim 2 n (by omega)).const_mul 2)).sub ((hlam_lim 3 n (by omega)).const_mul 2)).add
        ((hlam_lim 4 n (by omega)).const_mul 2))
    exact tendsto_nhds_unique hL hR
  · intro n hn
    have hL := (tendsto_trace_K_pow_mul_U (by omega : 3 ≤ n) D a hb isAxialRot_rotX.toIsSpin1Rot).comp hφ_atTop
    have hR : Tendsto (fun j => Matrix.trace ((K_mat (φ j + 1) D a b) ^ n * U_mat (φ j + 1) rotX)) atTop
        (nhds ((∑' i, lam 0 i ^ n) - (∑' i, lam 1 i ^ n))) := by
      simp_rw [d6_dec_X D a b _ n (by omega)]
      exact (hlam_lim 0 n (by omega)).sub (hlam_lim 1 n (by omega))
    exact tendsto_nhds_unique hL hR
  · intro n hn
    have hL := (tendsto_trace_K_pow_mul_U (by omega : 3 ≤ n) D a hb isAxialRot_rot6.toIsSpin1Rot).comp hφ_atTop
    have hR : Tendsto (fun j => Matrix.trace ((K_mat (φ j + 1) D a b) ^ n * U_mat (φ j + 1) rot6)) atTop
        (nhds ((∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) - 2 * (∑' i, lam 2 i ^ n) +
          (∑' i, lam 3 i ^ n) - (∑' i, lam 4 i ^ n))) := by
      simp_rw [d6_dec_R1 D a b _ n (by omega)]
      exact (((((hlam_lim 0 n (by omega)).add (hlam_lim 1 n (by omega))).sub
        ((hlam_lim 2 n (by omega)).const_mul 2)).add (hlam_lim 3 n (by omega))).sub
        (hlam_lim 4 n (by omega)))
    exact tendsto_nhds_unique hL hR
  · intro n hn
    have hL := (tendsto_trace_K_pow_mul_U (by omega : 3 ≤ n) D a hb isAxialRot_rot6_2.toIsSpin1Rot).comp hφ_atTop
    have hR : Tendsto (fun j => Matrix.trace ((K_mat (φ j + 1) D a b) ^ n * U_mat (φ j + 1) rot6_2)) atTop
        (nhds ((∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) + 2 * (∑' i, lam 2 i ^ n) -
          (∑' i, lam 3 i ^ n) - (∑' i, lam 4 i ^ n))) := by
      simp_rw [d6_dec_R2 D a b _ n (by omega)]
      exact (((((hlam_lim 0 n (by omega)).add (hlam_lim 1 n (by omega))).add
        ((hlam_lim 2 n (by omega)).const_mul 2)).sub (hlam_lim 3 n (by omega))).sub
        (hlam_lim 4 n (by omega)))
    exact tendsto_nhds_unique hL hR

end HaldaneD6Transport.Spin1D6Transfer
