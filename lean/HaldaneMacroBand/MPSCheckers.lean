import HaldaneMacroBand.Spin1MPS
import Mathlib.Tactic

/-!
# Pure-Kernel Integer MPS Certificate Checkers (`MPSCheckers`)

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
Date: 2 December 2026

Zero-`native_decide`, zero-`sorry` executable integer array checkers and mathematical soundness
bridges connecting compact integer certificate data directly to
`HaldaneMacroBand.Spin1MPS.symm_spectral_envelope_even` and concrete `H_spin1`:

1. Fast tail-recursive `Nat`/`Int` array combinators (`allBelow`, `sumIntBelow`) with exact real
   sum correspondence.
2. Exact integer `roundDiv` (`|a/b - roundDiv a b| ≤ 1`) and unified `O(d^3)` lower-triangular
   Cholesky + Gershgorin PSD checker (`checkCholFn` → `psd_of_checkCholFn`) plus `O(d^2)`
   weighted positive-vector operator-norm checker (`checkPosVecFn` → `quad_le_of_checkPosVecFn`).
3. Fast `O(χ^3)` `χ × χ` matrix-action checkers (`applyTTransInt`, `applyBTransScaledInt`,
   `traceT2Int`, `checkCBFactorized`) avoiding any `χ^2 × χ^2` matrix allocation.
4. One-call reflection-symmetric MPS certificate (`SymmMPSCert`, `W = I, r_neg = 0`) discharging
   concrete `H_spin1 L hn D rotI` variational energy bounds for all even `L ≥ L₀` and arbitrary
   anisotropy `D ∈ ℚ`.
-/

namespace HaldaneMacroBand.MPSCheckers

open scoped BigOperators Matrix Kronecker
open Matrix PurityBootstrap.Spin1Hamiltonian HaldaneMacroBand.Spin1MPS

/-! ## Section 1: Fast Pure-Kernel Integer Array Combinators & `roundDiv` -/

/-- Structural helper loop for `allBelow` (zero `WellFounded.Nat.fix`, pure kernel reduction). -/
def allBelowGo : ℕ → (ℕ → Bool) → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, p, i => if p i then allBelowGo rem p (i + 1) else false

/-- Fast tail-recursive universal quantifier over `0 ≤ i < n`. -/
@[inline] def allBelow (n : ℕ) (p : ℕ → Bool) : Bool :=
  allBelowGo n p 0

lemma allBelowGo_eq_true (p : ℕ → Bool) :
    ∀ (rem k : ℕ), allBelowGo rem p k = true ↔ ∀ i : ℕ, k ≤ i → i < k + rem → p i = true := by
  intro rem
  induction rem with
  | zero =>
    intro k
    simp only [allBelowGo, true_iff]
    intro i hki hin; omega
  | succ m ih =>
    intro k
    simp only [allBelowGo]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_forall]
      exact ⟨k, le_refl k, by omega, by simp [hp]⟩
    · simp only [↓reduceIte]
      rw [ih (k + 1)]
      constructor
      · intro hrest i hki hin
        by_cases hik : i = k
        · subst hik; exact hp
        · exact hrest i (by omega) (by omega)
      · intro hall i hk1 hin
        exact hall i (by omega) (by omega)

lemma allBelow_eq_true {n : ℕ} {p : ℕ → Bool} :
    allBelow n p = true ↔ ∀ i : Fin n, p i.1 = true := by
  unfold allBelow
  rw [allBelowGo_eq_true p n 0]
  constructor
  · intro h i; exact h i.1 (Nat.zero_le _) (by omega)
  · intro h i _ hin; exact h ⟨i, by omega⟩

/-- Structural helper loop for `sumIntBelow` (zero `WellFounded.Nat.fix`, pure kernel reduction). -/
def sumIntBelowGo : ℕ → (ℕ → ℤ) → ℕ → ℤ → ℤ
  | 0, _, _, acc => acc
  | rem + 1, f, i, acc => sumIntBelowGo rem f (i + 1) (acc + f i)

/-- Fast tail-recursive integer sum `∑_{0 ≤ i < n} f i`. -/
@[inline] def sumIntBelow (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  sumIntBelowGo n f 0 0

lemma sumIntBelowGo_eq (f : ℕ → ℤ) :
    ∀ (rem k : ℕ) (acc : ℤ),
      sumIntBelowGo rem f k acc = acc + ∑ i ∈ Finset.Ico k (k + rem), f i := by
  intro rem
  induction rem with
  | zero =>
    intro k acc
    simp [sumIntBelowGo]
  | succ m ih =>
    intro k acc
    simp only [sumIntBelowGo]
    rw [ih (k + 1) (acc + f k), add_assoc]
    have hlt : k < k + (m + 1) := by omega
    have heq : k + 1 + m = k + (m + 1) := by omega
    rw [heq, ← Finset.sum_eq_sum_Ico_succ_bot hlt]

lemma sumIntBelow_eq_finset_sum (n : ℕ) (f : ℕ → ℤ) :
    sumIntBelow n f = ∑ i : Fin n, f i.1 := by
  unfold sumIntBelow
  rw [sumIntBelowGo_eq f n 0 0, zero_add, zero_add]
  have h1 : ∑ i ∈ Finset.Ico 0 n, f i = ∑ i ∈ Finset.range n, f i := by
    rw [Nat.Ico_zero_eq_range]
  rw [h1, Fin.sum_univ_eq_sum_range]

lemma sumIntBelow_cast_real (n : ℕ) (f : ℕ → ℤ) :
    ((sumIntBelow n f : ℤ) : ℝ) = ∑ i : Fin n, (f i.1 : ℝ) := by
  rw [sumIntBelow_eq_finset_sum, Int.cast_sum]

lemma cast_natAbs_real (z : ℤ) : (((Int.natAbs z : ℤ) : ℝ)) = |(z : ℝ)| := by
  rw [Int.natCast_natAbs, Int.cast_abs]

/-- Safe total array accessors (zero-padded out of bounds). -/
@[inline] def get1 (a : Array ℤ) (i : ℕ) : ℤ := a.getD i 0
@[inline] def get2 (a : Array (Array ℤ)) (i j : ℕ) : ℤ := (a.getD i #[]).getD j 0
@[inline] def get3 (a : Array (Array (Array ℤ))) (s i j : ℕ) : ℤ := get2 (a.getD s #[]) i j
@[inline] def getNat (a : Array ℕ) (i : ℕ) : ℕ := a.getD i 0

lemma get1_ofFn {n : ℕ} (f : Fin n → ℤ) (i : Fin n) :
    get1 (Array.ofFn f) i.1 = f i := by
  simp [get1, Array.getD, i.2]

lemma get2_ofFn {m n : ℕ} (f : Fin m → Fin n → ℤ) (i : Fin m) (j : Fin n) :
    get2 (Array.ofFn fun a : Fin m => Array.ofFn fun b : Fin n => f a b) i.1 j.1 = f i j := by
  simp [get2, Array.getD, i.2, j.2]

/-- Nearest-integer rounding of `a / b` (for `b > 0`), with universal error `≤ 1/2` (hence `≤ 1`). -/
@[inline] def roundDiv (a b : ℤ) : ℤ := (2 * a + b) / (2 * b)

lemma abs_sub_roundDiv_le_one {a b : ℤ} (hb : 0 < b) :
    |(a : ℝ) / (b : ℝ) - (roundDiv a b : ℝ)| ≤ 1 := by
  have h2b : (0 : ℤ) < 2 * b := by omega
  have hmod_nn : 0 ≤ (2 * a + b) % (2 * b) := Int.emod_nonneg _ h2b.ne'
  have hmod_lt : (2 * a + b) % (2 * b) < 2 * b := Int.emod_lt_of_pos _ h2b
  have hdiv : (2 * b) * roundDiv a b + (2 * a + b) % (2 * b) = 2 * a + b := by
    unfold roundDiv; exact Int.mul_ediv_add_emod _ _
  have hmul : (2 * b) * roundDiv a b = 2 * (b * roundDiv a b) := by ring
  have h1 : -b ≤ 2 * (a - b * roundDiv a b) := by omega
  have h2 : 2 * (a - b * roundDiv a b) ≤ b := by omega
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h1_r : -(b : ℝ) ≤ 2 * ((a : ℝ) - (b : ℝ) * (roundDiv a b : ℝ)) := by exact_mod_cast h1
  have h2_r : 2 * ((a : ℝ) - (b : ℝ) * (roundDiv a b : ℝ)) ≤ (b : ℝ) := by exact_mod_cast h2
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hb_r]; nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hb_r]; nlinarith

/-- Force an `Int` expression to canonical WHNF once before entering an inner loop (kernel call-by-value!). -/
@[inline] def forceInt {α : Type*} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | Int.ofNat n => k (Int.ofNat n)
  | Int.negSucc n => k (Int.negSucc n)

lemma forceInt_eq {α : Type*} (z : ℤ) (k : ℤ → α) : forceInt z k = k z := by
  cases z <;> rfl

/-- Linear-pass tail-recursive dot product on two `List ℤ`s (`O(k)` vs `O(k^2)` indexed lookup in kernel!). -/
def dotListGo : List ℤ → List ℤ → ℤ → ℤ
  | a :: as, b :: bs, acc => dotListGo as bs (acc + a * b)
  | _, _, acc => acc

@[inline] def dotList (xs ys : List ℤ) : ℤ := dotListGo xs ys 0

lemma dotListGo_eq (xs ys : List ℤ) (acc : ℤ) :
    dotListGo xs ys acc = acc + ∑ k : Fin (min xs.length ys.length), xs.getD k.1 0 * ys.getD k.1 0 := by
  induction xs generalizing ys acc with
  | nil => simp [dotListGo]
  | cons a as ih =>
    cases ys with
    | nil => simp [dotListGo]
    | cons b bs =>
      simp only [dotListGo, List.length_cons]
      have hmin : min (as.length + 1) (bs.length + 1) = min as.length bs.length + 1 := by omega
      rw [ih bs (acc + a * b)]
      have hsum : ∑ k : Fin (min (as.length + 1) (bs.length + 1)), (a :: as).getD k.1 0 * (b :: bs).getD k.1 0 =
          a * b + ∑ k : Fin (min as.length bs.length), as.getD k.1 0 * bs.getD k.1 0 := by
        let e : Fin (min as.length bs.length + 1) ≃ Fin (min (as.length + 1) (bs.length + 1)) := finCongr hmin.symm
        rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
        simp only [e, finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_succ,
          List.getD_cons_zero, List.getD_cons_succ]
      rw [hsum]; ring

lemma dotList_array_eq (x y : Array ℤ) :
    dotList x.toList y.toList = sumIntBelow (min x.size y.size) (fun k => x.getD k 0 * y.getD k 0) := by
  unfold dotList
  rw [dotListGo_eq, zero_add, sumIntBelow_eq_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hxk : k.1 < x.size := lt_of_lt_of_le k.2 (Nat.min_le_left _ _)
  have hyk : k.1 < y.size := lt_of_lt_of_le k.2 (Nat.min_le_right _ _)
  simp [Array.getD, List.getD_eq_getElem?_getD, hxk, hyk]

/-- Lower-triangular `O(d^3)` Cholesky + Gershgorin PSD checker on an integer matrix generator
`aFn : ℕ → ℕ → ℤ` with diagonal safety margin `margin` (uses linear-pass `dotList`). -/
def checkCholFn (d : ℕ) (aFn : ℕ → ℕ → ℤ) (L : Array (Array ℤ)) (margin : ℤ) : Bool :=
  allBelow d (fun i => decide ((L.getD i #[]).size == i + 1)) &&
  allBelow d fun i =>
    let rowL := (L.getD i #[]).toList
    let diag := aFn i i - dotList rowL rowL
    let off := sumIntBelow d fun j =>
      if j == i then 0 else
        let colL := (L.getD j #[]).toList
        let dot := dotList rowL colL
        (Int.natAbs (aFn i j - dot) : ℤ)
    decide (off + margin ≤ diag)

/-- **Soundness of `checkCholFn`**: if `checkCholFn d aFn L margin = true`, `M` is symmetric,
`scale > 0`, `∀ i j, |scale * M i j - aFn i j| ≤ err`, and `d * err ≤ margin`, then `M ⪰ 0`! -/
theorem psd_of_checkCholFn {d : ℕ} {aFn : ℕ → ℕ → ℤ} {L : Array (Array ℤ)} {margin : ℤ}
    (hchk : checkCholFn d aFn L margin = true)
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : Mᵀ = M)
    {scale err : ℝ} (hscale : 0 < scale) (_herr_nn : 0 ≤ err)
    (happrox : ∀ i j : Fin d, |scale * M i j - (aFn i.1 j.1 : ℝ)| ≤ err)
    (hmargin : (d : ℝ) * err ≤ (margin : ℝ))
    (x : Fin d → ℝ) :
    0 ≤ dotProduct x (M.mulVec x) := by
  unfold checkCholFn at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hsizes, hrows⟩
  have hsz : ∀ i : Fin d, (L.getD i.1 #[]).size = i.1 + 1 := fun i => by
    have := allBelow_eq_true.mp hsizes i
    simp only [decide_eq_true_eq, beq_iff_eq] at this
    exact this
  let Lr : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i k => if k.1 ≤ i.1 then ((L.getD i.1 #[]).getD k.1 0 : ℝ) else 0
  have hdot : ∀ i j : Fin d,
      (∑ k : Fin d, Lr i k * Lr j k) =
        ((dotList (L.getD i.1 #[]).toList (L.getD j.1 #[]).toList : ℤ) : ℝ) := by
    intro i j
    rw [dotList_array_eq, hsz i, hsz j, show min (i.1 + 1) (j.1 + 1) = if i.1 ≤ j.1 then i.1 + 1 else j.1 + 1 by split_ifs <;> omega]
    set m : ℕ := if i.1 ≤ j.1 then i.1 + 1 else j.1 + 1
    have hm_le : m ≤ d := by dsimp [m]; split_ifs <;> omega
    rw [sumIntBelow_cast_real]
    have hsplit : (∑ k : Fin d, Lr i k * Lr j k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => k.1 < m), Lr i k * Lr j k := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k.1 < m)]
      have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬(k.1 < m)), Lr i k * Lr j k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnot : ¬(k.1 < m) := (Finset.mem_filter.mp hk).2
        simp only [Lr, Matrix.of_apply]
        by_cases hki : k.1 ≤ i.1
        · have hkj : ¬(k.1 ≤ j.1) := by dsimp [m] at hnot; split_ifs at hnot <;> omega
          simp [hkj]
        · simp [hki]
      linarith
    rw [hsplit]
    refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
      (fun k hk => ?_)
    have hlt : k.1 < m := (Finset.mem_filter.mp hk).2
    have hki : k.1 ≤ i.1 := by dsimp [m] at hlt; split_ifs at hlt <;> omega
    have hkj : k.1 ≤ j.1 := by dsimp [m] at hlt; split_ifs at hlt <;> omega
    simp only [Lr, Matrix.of_apply, hki, hkj, ↓reduceIte, Int.cast_mul]
  have hgersh : ∀ i : Fin d,
      ∑ j ∈ Finset.univ.erase i, |scale * M i j - ∑ k : Fin d, Lr i k * Lr j k| ≤
        scale * M i i - ∑ k : Fin d, Lr i k * Lr i k := by
    intro i
    have hi_chk := allBelow_eq_true.mp hrows i
    simp only [decide_eq_true_eq] at hi_chk
    have hi_r :
        ((sumIntBelow d (fun j =>
          if j == i.1 then (0 : ℤ) else
            (Int.natAbs (aFn i.1 j -
              dotList (L.getD i.1 #[]).toList (L.getD j #[]).toList) : ℤ)) : ℤ) : ℝ) +
          (margin : ℝ) ≤
        (aFn i.1 i.1 : ℝ) -
          ((dotList (L.getD i.1 #[]).toList (L.getD i.1 #[]).toList : ℤ) : ℝ) := by
      have hcast : (((sumIntBelow d (fun j =>
          if j == i.1 then (0 : ℤ) else
            (Int.natAbs (aFn i.1 j -
              dotList (L.getD i.1 #[]).toList (L.getD j #[]).toList) : ℤ)) + margin : ℤ) : ℝ)) ≤
        ((aFn i.1 i.1 - dotList (L.getD i.1 #[]).toList (L.getD i.1 #[]).toList : ℤ) : ℝ) := by
        exact_mod_cast hi_chk
      simpa only [Int.cast_add, Int.cast_sub] using hcast
    have hdiag_dot : ∑ k : Fin d, Lr i k * Lr i k =
        ((dotList (L.getD i.1 #[]).toList (L.getD i.1 #[]).toList : ℤ) : ℝ) := hdot i i
    have hdiag_ge : (aFn i.1 i.1 : ℝ) - ∑ k : Fin d, Lr i k * Lr i k - err ≤
        scale * M i i - ∑ k : Fin d, Lr i k * Lr i k := by
      have ha := (abs_le.mp (happrox i i)).1
      linarith
    have hoff_eq :
        ((sumIntBelow d (fun j =>
          if j == i.1 then (0 : ℤ) else
            (Int.natAbs (aFn i.1 j -
              dotList (L.getD i.1 #[]).toList (L.getD j #[]).toList) : ℤ)) : ℤ) : ℝ) =
        ∑ j ∈ Finset.univ.erase i, |(aFn i.1 j.1 : ℝ) - ∑ k : Fin d, Lr i k * Lr j k| := by
      rw [sumIntBelow_cast_real, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hself : ((if i.1 == i.1 then (0 : ℤ) else
          (Int.natAbs (aFn i.1 i.1 -
            dotList (L.getD i.1 #[]).toList (L.getD i.1 #[]).toList) : ℤ) : ℤ) : ℝ) = 0 := by simp
      rw [hself, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j.1 ≠ i.1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hbeq : (j.1 == i.1) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [cast_natAbs_real, Int.cast_sub, hdot i j]
    have hoff_le : ∑ j ∈ Finset.univ.erase i, |scale * M i j - ∑ k : Fin d, Lr i k * Lr j k| ≤
        (∑ j ∈ Finset.univ.erase i, |(aFn i.1 j.1 : ℝ) - ∑ k : Fin d, Lr i k * Lr j k|) +
          ((d : ℝ) - 1) * err := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          |scale * M i j - ∑ k : Fin d, Lr i k * Lr j k| ≤
            |(aFn i.1 j.1 : ℝ) - ∑ k : Fin d, Lr i k * Lr j k| + err := fun j _ => by
        have h1 := happrox i j
        have htri : |scale * M i j - ∑ k : Fin d, Lr i k * Lr j k| ≤
            |scale * M i j - (aFn i.1 j.1 : ℝ)| + |(aFn i.1 j.1 : ℝ) - ∑ k : Fin d, Lr i k * Lr j k| := by
          have heq : scale * M i j - ∑ k : Fin d, Lr i k * Lr j k =
              (scale * M i j - (aFn i.1 j.1 : ℝ)) + ((aFn i.1 j.1 : ℝ) - ∑ k : Fin d, Lr i k * Lr j k) := by ring
          rw [heq]; exact abs_add_le _ _
        linarith
      calc ∑ j ∈ Finset.univ.erase i, |scale * M i j - ∑ k : Fin d, Lr i k * Lr j k|
          ≤ ∑ j ∈ Finset.univ.erase i, (|(aFn i.1 j.1 : ℝ) - ∑ k : Fin d, Lr i k * Lr j k| + err) :=
            Finset.sum_le_sum hterm
        _ = (∑ j ∈ Finset.univ.erase i, |(aFn i.1 j.1 : ℝ) - ∑ k : Fin d, Lr i k * Lr j k|) +
              ((Finset.univ.erase i).card : ℝ) * err := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = (∑ j ∈ Finset.univ.erase i, |(aFn i.1 j.1 : ℝ) - ∑ k : Fin d, Lr i k * Lr j k|) +
              ((d : ℝ) - 1) * err := by
            have hcard : (Finset.univ.erase i).card = d - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            have hd1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.2)
            rw [hcard, Nat.cast_sub hd1, Nat.cast_one]
    rw [hoff_eq] at hi_r
    rw [← hdiag_dot] at hi_r
    linarith
  exact psd_of_chol_gersh M Lr hM hscale hgersh x

/-- `O(d^2)` weighted positive-vector row-sum checker (`q_den * ∑ |M_ij| u_j ≤ q_num * W_i * u_i`). -/
def checkPosVecFn (d : ℕ) (mFn : ℕ → ℕ → ℤ) (wFn : ℕ → ℤ) (u : Array ℤ) (q_num q_den : ℤ) : Bool :=
  decide (0 < q_den) &&
  allBelow d fun i =>
    let ui := get1 u i
    decide (0 < ui) &&
    decide (q_den * sumIntBelow d (fun j => (Int.natAbs (mFn i j) : ℤ) * get1 u j) ≤
      q_num * wFn i * ui)

/-- **Soundness of `checkPosVecFn`**: directly invokes `Spin1MPS.symm_quad_le_weighted_rowsum`. -/
theorem quad_le_of_checkPosVecFn {d : ℕ} {mFn : ℕ → ℕ → ℤ} {wFn : ℕ → ℤ} {u : Array ℤ}
    {q_num q_den : ℤ} (hchk : checkPosVecFn d mFn wFn u q_num q_den = true)
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : Mᵀ = M)
    (hMeq : ∀ i j : Fin d, M i j = (mFn i.1 j.1 : ℝ))
    (y : Fin d → ℝ) :
    |dotProduct y (M.mulVec y)| ≤
      ((q_num : ℝ) / (q_den : ℝ)) * ∑ i : Fin d, (wFn i.1 : ℝ) * (y i) ^ 2 := by
  unfold checkPosVecFn at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hqd_pos, hall⟩
  have hqd_r : (0 : ℝ) < (q_den : ℝ) := by exact_mod_cast hqd_pos
  have hu_pos : ∀ i : Fin d, (0 : ℝ) < (get1 u i.1 : ℝ) := fun i => by
    have hi := allBelow_eq_true.mp hall i
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    exact_mod_cast hi.1
  have hrow : ∀ i : Fin d,
      ∑ j : Fin d, |M i j| * (get1 u j.1 : ℝ) ≤
        ((q_num : ℝ) / (q_den : ℝ)) * ((wFn i.1 : ℝ) * (get1 u i.1 : ℝ)) := fun i => by
    have hi := allBelow_eq_true.mp hall i
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    have hi_r : (q_den : ℝ) * ((sumIntBelow d (fun j => (Int.natAbs (mFn i.1 j) : ℤ) * get1 u j) : ℤ) : ℝ) ≤
        (q_num : ℝ) * (wFn i.1 : ℝ) * (get1 u i.1 : ℝ) := by exact_mod_cast hi.2
    rw [sumIntBelow_cast_real] at hi_r
    have hsum_eq : (∑ j : Fin d, (((Int.natAbs (mFn i.1 j.1) : ℤ) * get1 u j.1 : ℤ) : ℝ)) =
        ∑ j : Fin d, |M i j| * (get1 u j.1 : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hMeq i j, Int.cast_mul, cast_natAbs_real]
    rw [hsum_eq] at hi_r
    rw [div_mul_eq_mul_div, le_div_iff₀ hqd_r]
    linarith
  exact symm_quad_le_weighted_rowsum M hM (fun i => (wFn i.1 : ℝ)) (fun i => (get1 u i.1 : ℝ)) hu_pos hrow y

/-! ## Section 2: Fast `O(χ^3)` Integer Matrix Actions (`Tᵀ`, `B_shifted_symmᵀ`, `C_B`, `Tr(T^2)`) -/

/-- Lift a `χ × χ` integer array to a real matrix. -/
def matOfArr (χ : ℕ) (X : Array (Array ℤ)) : Matrix (Fin χ) (Fin χ) ℝ :=
  Matrix.of fun i j => (get2 X i.1 j.1 : ℝ)

/-- Lift a `3 × χ × χ` integer MPS tensor array to `Fin 3 → Matrix (Fin χ) (Fin χ) ℝ`. -/
def matAOfArr (χ : ℕ) (A : Array (Array (Array ℤ))) : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ :=
  fun s => Matrix.of fun i j => (get3 A s.1 i.1 j.1 : ℝ)

/-- Lift a `χ × χ` integer array to a real vector indexed by `Fin χ × Fin χ`. -/
def vecOfMat2 (χ : ℕ) (V : Array (Array ℤ)) : Fin χ × Fin χ → ℝ :=
  fun p => (get2 V p.1.1 p.2.1 : ℝ)

/-- Exact `χ × χ` integer matrix product `X * Y`. -/
def matMulInt (χ : ℕ) (X Y : Array (Array ℤ)) : Array (Array ℤ) :=
  Array.ofFn fun i : Fin χ =>
    Array.ofFn fun j : Fin χ =>
      sumIntBelow χ fun k => get2 X i.1 k * get2 Y k j.1

/-- Exact `χ × χ` integer transposed matrix product `Xᵀ * Y`. -/
def matTMulInt (χ : ℕ) (X Y : Array (Array ℤ)) : Array (Array ℤ) :=
  Array.ofFn fun i : Fin χ =>
    Array.ofFn fun j : Fin χ =>
      sumIntBelow χ fun k => get2 X k i.1 * get2 Y k j.1

/-- Exact `χ × χ` Kronecker-transpose action `(X ⊗ Y)ᵀ *ᵥ V = Xᵀ * V * Y`. -/
def applyKronTInt (χ : ℕ) (X Y V : Array (Array ℤ)) : Array (Array ℤ) :=
  matMulInt χ (matTMulInt χ X V) Y

/-- Pointwise linear combination `c₁ • X + c₂ • Y` of `χ × χ` integer arrays. -/
def matLinCombInt (χ : ℕ) (c₁ : ℤ) (X : Array (Array ℤ)) (c₂ : ℤ) (Y : Array (Array ℤ)) :
    Array (Array ℤ) :=
  Array.ofFn fun i : Fin χ =>
    Array.ofFn fun j : Fin χ =>
      c₁ * get2 X i.1 j.1 + c₂ * get2 Y i.1 j.1

lemma matOfArr_matMulInt (χ : ℕ) (X Y : Array (Array ℤ)) :
    matOfArr χ (matMulInt χ X Y) = matOfArr χ X * matOfArr χ Y := by
  ext i j
  simp only [matOfArr, matMulInt, Matrix.of_apply, Matrix.mul_apply, get2_ofFn]
  rw [sumIntBelow_cast_real]
  refine Finset.sum_congr rfl fun k _ => by push_cast; rfl

lemma matOfArr_matTMulInt (χ : ℕ) (X Y : Array (Array ℤ)) :
    matOfArr χ (matTMulInt χ X Y) = (matOfArr χ X)ᵀ * matOfArr χ Y := by
  ext i j
  simp only [matOfArr, matTMulInt, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, get2_ofFn]
  rw [sumIntBelow_cast_real]
  refine Finset.sum_congr rfl fun k _ => by push_cast; rfl

lemma vecOfMat2_applyKronTInt (χ : ℕ) (X Y V : Array (Array ℤ)) :
    vecOfMat2 χ (applyKronTInt χ X Y V) =
      (((matOfArr χ X) ⊗ₖ (matOfArr χ Y))ᵀ).mulVec (vecOfMat2 χ V) := by
  funext ⟨i, j⟩
  have hmat := matOfArr_matMulInt χ (matTMulInt χ X V) Y
  rw [matOfArr_matTMulInt] at hmat
  have hij := congrFun (congrFun hmat i) j
  simp only [vecOfMat2, applyKronTInt]
  change (matOfArr χ (matMulInt χ (matTMulInt χ X V) Y)) i j = _
  rw [hij]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [matOfArr, vecOfMat2, Matrix.of_apply]; ring

lemma vecOfMat2_matLinCombInt (χ : ℕ) (c₁ : ℤ) (X : Array (Array ℤ)) (c₂ : ℤ) (Y : Array (Array ℤ)) :
    vecOfMat2 χ (matLinCombInt χ c₁ X c₂ Y) =
      (c₁ : ℝ) • vecOfMat2 χ X + (c₂ : ℝ) • vecOfMat2 χ Y := by
  funext ⟨i, j⟩
  simp [vecOfMat2, matLinCombInt, get2_ofFn]

/-- Exact integer action `(T_mps A)ᵀ *ᵥ V` in `O(χ^3)`. -/
def applyTTransInt (χ : ℕ) (A : Array (Array (Array ℤ))) (V : Array (Array ℤ)) : Array (Array ℤ) :=
  let A0 := A.getD 0 #[]
  let A1 := A.getD 1 #[]
  let A2 := A.getD 2 #[]
  let t0 := applyKronTInt χ A0 A0 V
  let t1 := applyKronTInt χ A1 A1 V
  let t2 := applyKronTInt χ A2 A2 V
  matLinCombInt χ 1 (matLinCombInt χ 1 t0 1 t1) 1 t2

lemma vecOfMat2_applyTTransInt (χ : ℕ) (A : Array (Array (Array ℤ))) (V : Array (Array ℤ)) :
    vecOfMat2 χ (applyTTransInt χ A V) =
      ((T_mps (matAOfArr χ A))ᵀ).mulVec (vecOfMat2 χ V) := by
  have hA0 : matOfArr χ (A.getD 0 #[]) = matAOfArr χ A 0 := rfl
  have hA1 : matOfArr χ (A.getD 1 #[]) = matAOfArr χ A 1 := rfl
  have hA2 : matOfArr χ (A.getD 2 #[]) = matAOfArr χ A 2 := rfl
  unfold applyTTransInt
  rw [vecOfMat2_matLinCombInt, vecOfMat2_matLinCombInt,
    vecOfMat2_applyKronTInt, vecOfMat2_applyKronTInt, vecOfMat2_applyKronTInt,
    hA0, hA1, hA2]
  have hT : T_mps (matAOfArr χ A) =
      (matAOfArr χ A 0 ⊗ₖ matAOfArr χ A 0) +
      (matAOfArr χ A 1 ⊗ₖ matAOfArr χ A 1) +
      (matAOfArr χ A 2 ⊗ₖ matAOfArr χ A 2) := by
    simp [T_mps, Fin.sum_univ_three]
  rw [hT, Matrix.transpose_add, Matrix.transpose_add, Matrix.add_mulVec, Matrix.add_mulVec]
  simp

/-- Exact integer action `(2 * c_den) • (B_shifted_symm A (D_num/c_den) (a_num/c_den))ᵀ *ᵥ V`
using only 15 `χ × χ` matrix multiplications (zero `χ^2 × χ^2` allocations!). -/
def applyBTransScaledInt (χ : ℕ) (A : Array (Array (Array ℤ)))
    (D_num a_num c_den : ℤ) (V : Array (Array ℤ)) : Array (Array ℤ) :=
  let A0 := A.getD 0 #[]
  let A1 := A.getD 1 #[]
  let A2 := A.getD 2 #[]
  let eSz := fun X => matLinCombInt χ 1 (applyKronTInt χ A0 A0 X) (-1) (applyKronTInt χ A2 A2 X)
  let eSzSq := fun X => matLinCombInt χ 1 (applyKronTInt χ A0 A0 X) 1 (applyKronTInt χ A2 A2 X)
  let eSp := fun X => matLinCombInt χ 1 (applyKronTInt χ A0 A1 X) 1 (applyKronTInt χ A1 A2 X)
  let eSm := fun X => matLinCombInt χ 1 (applyKronTInt χ A1 A0 X) 1 (applyKronTInt χ A2 A1 X)
  let o1 := eSz (eSz V)
  let o2 := eSm (eSp V)
  let o3 := eSp (eSm V)
  let oSum := matLinCombInt χ 1 (matLinCombInt χ 1 o1 1 o2) 1 o3
  let TV := applyTTransInt χ A V
  let TTV := applyTTransInt χ A TV
  if D_num == 0 then
    matLinCombInt χ (2 * c_den) oSum (2 * a_num) TTV
  else
    let vt := applyTTransInt χ A (eSzSq V)
    let tv := eSzSq TV
    let dSum := matLinCombInt χ 1 vt 1 tv
    matLinCombInt χ 1 (matLinCombInt χ (2 * c_den) oSum D_num dSum) (2 * a_num) TTV

lemma vecOfMat2_applyBTransScaledInt (χ : ℕ) (A : Array (Array (Array ℤ)))
    (D_num a_num c_den : ℤ) (hc_ne : (c_den : ℝ) ≠ 0) (V : Array (Array ℤ)) :
    vecOfMat2 χ (applyBTransScaledInt χ A D_num a_num c_den V) =
      (2 * (c_den : ℝ)) •
        ((B_shifted_symm (matAOfArr χ A) ((D_num : ℝ) / (c_den : ℝ)) ((a_num : ℝ) / (c_den : ℝ)))ᵀ).mulVec
          (vecOfMat2 χ V) := by
  have hA0 : matOfArr χ (A.getD 0 #[]) = matAOfArr χ A 0 := rfl
  have hA1 : matOfArr χ (A.getD 1 #[]) = matAOfArr χ A 1 := rfl
  have hA2 : matOfArr χ (A.getD 2 #[]) = matAOfArr χ A 2 := rfl
  have hSz : ∀ X, vecOfMat2 χ (matLinCombInt χ 1 (applyKronTInt χ (A.getD 0 #[]) (A.getD 0 #[]) X)
      (-1) (applyKronTInt χ (A.getD 2 #[]) (A.getD 2 #[]) X)) =
      ((E_Sz (matAOfArr χ A))ᵀ).mulVec (vecOfMat2 χ X) := by
    intro X
    rw [vecOfMat2_matLinCombInt, vecOfMat2_applyKronTInt, vecOfMat2_applyKronTInt, hA0, hA2]
    have hE : E_Sz (matAOfArr χ A) = (matAOfArr χ A 0 ⊗ₖ matAOfArr χ A 0) -
        (matAOfArr χ A 2 ⊗ₖ matAOfArr χ A 2) := by
      simp [E_Sz, E_op, Sz_sz, Fin.sum_univ_three]; abel
    rw [hE, Matrix.transpose_sub, Matrix.sub_mulVec]
    simp [sub_eq_add_neg]
  have hSzSq : ∀ X, vecOfMat2 χ (matLinCombInt χ 1 (applyKronTInt χ (A.getD 0 #[]) (A.getD 0 #[]) X)
      1 (applyKronTInt χ (A.getD 2 #[]) (A.getD 2 #[]) X)) =
      ((E_SzSq (matAOfArr χ A))ᵀ).mulVec (vecOfMat2 χ X) := by
    intro X
    rw [vecOfMat2_matLinCombInt, vecOfMat2_applyKronTInt, vecOfMat2_applyKronTInt, hA0, hA2]
    have hE : E_SzSq (matAOfArr χ A) = (matAOfArr χ A 0 ⊗ₖ matAOfArr χ A 0) +
        (matAOfArr χ A 2 ⊗ₖ matAOfArr χ A 2) := by
      simp [E_SzSq, E_op, SzSq_sz, Fin.sum_univ_three]
    rw [hE, Matrix.transpose_add, Matrix.add_mulVec]; simp
  have hSp : ∀ X, vecOfMat2 χ (matLinCombInt χ 1 (applyKronTInt χ (A.getD 0 #[]) (A.getD 1 #[]) X)
      1 (applyKronTInt χ (A.getD 1 #[]) (A.getD 2 #[]) X)) =
      ((E_Sp (matAOfArr χ A))ᵀ).mulVec (vecOfMat2 χ X) := by
    intro X
    rw [vecOfMat2_matLinCombInt, vecOfMat2_applyKronTInt, vecOfMat2_applyKronTInt, hA0, hA1, hA2]
    have hE : E_Sp (matAOfArr χ A) = (matAOfArr χ A 0 ⊗ₖ matAOfArr χ A 1) +
        (matAOfArr χ A 1 ⊗ₖ matAOfArr χ A 2) := by
      simp [E_Sp, E_op, Sp_sz, Fin.sum_univ_three]
    rw [hE, Matrix.transpose_add, Matrix.add_mulVec]; simp
  have hSm : ∀ X, vecOfMat2 χ (matLinCombInt χ 1 (applyKronTInt χ (A.getD 1 #[]) (A.getD 0 #[]) X)
      1 (applyKronTInt χ (A.getD 2 #[]) (A.getD 1 #[]) X)) =
      ((E_Sm (matAOfArr χ A))ᵀ).mulVec (vecOfMat2 χ X) := by
    intro X
    rw [vecOfMat2_matLinCombInt, vecOfMat2_applyKronTInt, vecOfMat2_applyKronTInt, hA0, hA1, hA2]
    have hE : E_Sm (matAOfArr χ A) = (matAOfArr χ A 1 ⊗ₖ matAOfArr χ A 0) +
        (matAOfArr χ A 2 ⊗ₖ matAOfArr χ A 1) := by
      simp [E_Sm, E_op, Sm_sz, Fin.sum_univ_three]
    rw [hE, Matrix.transpose_add, Matrix.add_mulVec]; simp
  have hmul : ∀ (P Q : Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ) (v : Fin χ × Fin χ → ℝ),
      Qᵀ.mulVec (Pᵀ.mulVec v) = (P * Q)ᵀ.mulVec v := fun P Q v => by
    rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
  have hBexp : (2 * (c_den : ℝ)) •
      ((B_shifted_symm (matAOfArr χ A) ((D_num : ℝ) / (c_den : ℝ)) ((a_num : ℝ) / (c_den : ℝ)))ᵀ).mulVec
        (vecOfMat2 χ V) =
      (2 * (c_den : ℝ)) • (((E_Sz (matAOfArr χ A) * E_Sz (matAOfArr χ A))ᵀ).mulVec (vecOfMat2 χ V) +
        ((E_Sp (matAOfArr χ A) * E_Sm (matAOfArr χ A))ᵀ).mulVec (vecOfMat2 χ V) +
        ((E_Sm (matAOfArr χ A) * E_Sp (matAOfArr χ A))ᵀ).mulVec (vecOfMat2 χ V)) +
      (D_num : ℝ) • (((E_SzSq (matAOfArr χ A) * T_mps (matAOfArr χ A))ᵀ).mulVec (vecOfMat2 χ V) +
        ((T_mps (matAOfArr χ A) * E_SzSq (matAOfArr χ A))ᵀ).mulVec (vecOfMat2 χ V)) +
      (2 * (a_num : ℝ)) • (((T_mps (matAOfArr χ A) * T_mps (matAOfArr χ A))ᵀ).mulVec (vecOfMat2 χ V)) := by
    unfold B_shifted_symm O_Heis
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      smul_add, smul_smul]
    have hD : 2 * (c_den : ℝ) * ((D_num : ℝ) / (c_den : ℝ) / 2) = (D_num : ℝ) := by field_simp
    have ha : 2 * (c_den : ℝ) * ((a_num : ℝ) / (c_den : ℝ)) = 2 * (a_num : ℝ) := by field_simp
    rw [hD, ha]
  unfold applyBTransScaledInt
  by_cases hD0 : D_num = 0
  · have hbeq : (D_num == 0) = true := beq_iff_eq.mpr hD0
    simp only [hbeq, ↓reduceIte]
    rw [vecOfMat2_matLinCombInt, vecOfMat2_matLinCombInt, vecOfMat2_matLinCombInt,
      hSz, hSz, hSm, hSp, hSp, hSm, vecOfMat2_applyTTransInt, vecOfMat2_applyTTransInt,
      hmul, hmul, hmul, hmul, hBexp, hD0]
    simp
  · have hbeq : (D_num == 0) = false := beq_false_of_ne hD0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [vecOfMat2_matLinCombInt, vecOfMat2_matLinCombInt, vecOfMat2_matLinCombInt,
      vecOfMat2_matLinCombInt,
      hSz, hSz, hSm, hSp, hSp, hSm,
      vecOfMat2_matLinCombInt,
      vecOfMat2_applyTTransInt, hSzSq, hSzSq, vecOfMat2_applyTTransInt,
      vecOfMat2_applyTTransInt, vecOfMat2_applyTTransInt,
      hmul, hmul, hmul, hmul, hmul, hmul, hBexp]
    simp

/-- Exact integer `Tr((T_mps A)^2) = ∑_{s,t} (Tr(A_s A_t))^2` (inline zero-guarded, zero matrix alloc). -/
def traceT2Int (χ : ℕ) (A : Array (Array (Array ℤ))) : ℤ :=
  sumIntBelow 3 fun s =>
    let As := A.getD s #[]
    sumIntBelow 3 fun t =>
      let At := A.getD t #[]
      let tr := sumIntBelow χ fun i =>
        sumIntBelow χ fun k =>
          let a := get2 As i k
          if a == 0 then 0 else a * get2 At k i
      tr * tr

lemma traceT2Int_cast_real (χ : ℕ) (A : Array (Array (Array ℤ))) :
    ((traceT2Int χ A : ℤ) : ℝ) = Matrix.trace (T_mps (matAOfArr χ A) * T_mps (matAOfArr χ A)) := by
  rw [trace_T_mps_sq]
  unfold traceT2Int
  rw [sumIntBelow_cast_real]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sumIntBelow_cast_real]
  refine Finset.sum_congr rfl fun t _ => ?_
  have htr : ((sumIntBelow χ (fun i =>
      sumIntBelow χ (fun k => let a := get2 (A.getD s.1 #[]) i k; if a == 0 then 0 else a * get2 (A.getD t.1 #[]) k i)) : ℤ) : ℝ) =
      Matrix.trace (matAOfArr χ A s * matAOfArr χ A t) := by
    rw [sumIntBelow_cast_real]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matAOfArr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sumIntBelow_cast_real]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ((if get2 (A.getD s.1 #[]) i.1 k.1 == 0 then 0
        else get2 (A.getD s.1 #[]) i.1 k.1 * get2 (A.getD t.1 #[]) k.1 i.1 : ℤ) : ℝ) =
      (get2 (A.getD s.1 #[]) i.1 k.1 : ℝ) * (get2 (A.getD t.1 #[]) k.1 i.1 : ℝ)
    have hmul : ∀ x y : ℤ, ((if x == 0 then 0 else x * y : ℤ) : ℝ) = (x : ℝ) * (y : ℝ) := fun x y => by
      by_cases hx : x = 0
      · simp [hx]
      · have hbf : (x == 0) = false := beq_false_of_ne hx
        simp [hbf]
    exact hmul (get2 (A.getD s.1 #[]) i.1 k.1) (get2 (A.getD t.1 #[]) k.1 i.1)
  push_cast
  rw [htr, sq]

/-- Diagonal contribution to the exact factorized `C_B` integer bound. -/
def cbDiagInt (D_num a_num c_den : ℤ) (m2n_arr : Array (Array ℤ)) : ℤ :=
  let msz : ℕ → ℤ := fun s => if s == 0 then 1 else if s == 1 then 0 else -1
  sumIntBelow 3 fun s =>
    sumIntBelow 3 fun t =>
      let ms := msz s
      let mt := msz t
      let coeff2c := 2 * c_den * (ms * mt) + D_num * (ms * ms + mt * mt) + 2 * a_num
      let m := get2 m2n_arr s t
      (Int.natAbs coeff2c : ℤ) * (m * m)

/-- Off-diagonal contribution to the exact factorized `C_B` integer bound. -/
def cbOffInt (m2n_arr : Array (Array ℤ)) : ℤ :=
  2 * (get2 m2n_arr 0 1 * get2 m2n_arr 1 0 + get2 m2n_arr 1 2 * get2 m2n_arr 2 1 +
       get2 m2n_arr 0 2 * get2 m2n_arr 1 1 + get2 m2n_arr 1 1 * get2 m2n_arr 2 0)

/-- Zero-guarded entrywise matrix multiplication `(X * Y)_{ij}` (skips zero rows/entries in kernel!). -/
@[inline] def matMulEntry (χ : ℕ) (X Y : Array (Array ℤ)) (i j : ℕ) : ℤ :=
  sumIntBelow χ fun k =>
    let xik := get2 X i k
    if xik == 0 then 0 else xik * get2 Y k j

lemma matMulEntry_cast_real (χ : ℕ) (X Y : Array (Array ℤ)) (i j : Fin χ) :
    ((matMulEntry χ X Y i.1 j.1 : ℤ) : ℝ) = (matOfArr χ X * matOfArr χ Y) i j := by
  unfold matMulEntry
  rw [sumIntBelow_cast_real]
  simp only [Matrix.mul_apply, matOfArr, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h0 : get2 X i.1 k.1 = 0
  · simp [h0]
  · have hbf : (get2 X i.1 k.1 == 0) = false := beq_false_of_ne h0
    simp [hbf]

/-- Pure-kernel factorized `χ × χ` row-sum checker for `C_B` on `B_shifted_symm` (inline zero-guarded). -/
def checkCBFactorized (χ : ℕ) (A : Array (Array (Array ℤ))) (D_num a_num c_den : ℤ)
    (p_arr : Array ℤ) (m2n_arr : Array (Array ℤ)) (CB_num CB_den : ℤ) : Bool :=
  decide (0 < c_den) && decide (0 < CB_den) && decide (0 ≤ CB_num) &&
  allBelow χ (fun i => decide (0 < get1 p_arr i)) &&
  allBelow 3 (fun s =>
    let As := A.getD s #[]
    allBelow 3 fun t =>
      let At := A.getD t #[]
      let m := get2 m2n_arr s t
      decide (0 ≤ m) &&
      allBelow χ fun i =>
        decide (sumIntBelow χ (fun j => (Int.natAbs (matMulEntry χ As At i j) : ℤ) * get1 p_arr j) ≤ m * get1 p_arr i)) &&
  decide (CB_den * (cbDiagInt D_num a_num c_den m2n_arr + 2 * c_den * cbOffInt m2n_arr) ≤ 2 * c_den * CB_num)

/-- Entrywise equality verifier between a precomputed `χ × χ` array `X` and an integer function `f`. -/
def checkEqArr2 (χ : ℕ) (X : Array (Array ℤ)) (f : ℕ → ℕ → ℤ) : Bool :=
  allBelow χ fun i => allBelow χ fun j => decide (get2 X i j == f i j)

lemma get2_eq_of_checkEqArr2 {χ : ℕ} {X : Array (Array ℤ)} {f : ℕ → ℕ → ℤ}
    (h : checkEqArr2 χ X f = true) (i j : Fin χ) : get2 X i.1 j.1 = f i.1 j.1 := by
  have hij := allBelow_eq_true.mp (allBelow_eq_true.mp h i) j
  simpa only [decide_eq_true_eq, beq_iff_eq] using hij

/-- Sparse zero-guarded `(Lᵀ * V * R)_{ij} = ((L ⊗ₖ R)ᵀ *ᵥ vec(V))_{ij}` entry evaluator. -/
@[inline] def kronTEntry (χ : ℕ) (L R V : Array (Array ℤ)) (i j : ℕ) : ℤ :=
  sumIntBelow χ fun k =>
    let lki := get2 L k i
    if lki == 0 then 0
    else lki * sumIntBelow χ fun m =>
      let rmj := get2 R m j
      if rmj == 0 then 0 else get2 V k m * rmj

lemma kronTEntry_cast_real (χ : ℕ) (L R V : Array (Array ℤ)) (p : Fin χ × Fin χ) :
    ((kronTEntry χ L R V p.1.1 p.2.1 : ℤ) : ℝ) =
      (((matOfArr χ L ⊗ₖ matOfArr χ R)ᵀ).mulVec (vecOfMat2 χ V)) p := by
  unfold kronTEntry
  rw [sumIntBelow_cast_real]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, matOfArr, Matrix.of_apply, vecOfMat2]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hL : get2 L k.1 p.1.1 = 0
  · simp only [hL, beq_self_eq_true, ↓reduceIte, Int.cast_zero, zero_mul]
    exact (Finset.sum_eq_zero fun m _ => by simp).symm
  · have hbfL : (get2 L k.1 p.1.1 == 0) = false := beq_false_of_ne hL
    simp only [hbfL, Bool.false_eq_true, ↓reduceIte, Int.cast_mul, sumIntBelow_cast_real, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hR : get2 R m.1 p.2.1 = 0
    · simp [hR]
    · have hbfR : (get2 R m.1 p.2.1 == 0) = false := beq_false_of_ne hR
      simp only [hbfR, Bool.false_eq_true, ↓reduceIte, Int.cast_mul]; ring

/-- Sparse zero-guarded `(T_mps A)ᵀ *ᵥ V` entry evaluator. -/
@[inline] def applyTTransEntry (χ : ℕ) (A : Array (Array (Array ℤ))) (V : Array (Array ℤ)) (i j : ℕ) : ℤ :=
  kronTEntry χ (A.getD 0 #[]) (A.getD 0 #[]) V i j +
  kronTEntry χ (A.getD 1 #[]) (A.getD 1 #[]) V i j +
  kronTEntry χ (A.getD 2 #[]) (A.getD 2 #[]) V i j

lemma applyTTransEntry_cast_real (χ : ℕ) (A : Array (Array (Array ℤ))) (V : Array (Array ℤ)) (p : Fin χ × Fin χ) :
    ((applyTTransEntry χ A V p.1.1 p.2.1 : ℤ) : ℝ) =
      (((T_mps (matAOfArr χ A))ᵀ).mulVec (vecOfMat2 χ V)) p := by
  unfold applyTTransEntry
  simp only [Int.cast_add, kronTEntry_cast_real]
  have hA0 : matOfArr χ (A.getD 0 #[]) = matAOfArr χ A 0 := by ext i j; simp [matOfArr, matAOfArr, get3]
  have hA1 : matOfArr χ (A.getD 1 #[]) = matAOfArr χ A 1 := by ext i j; simp [matOfArr, matAOfArr, get3]
  have hA2 : matOfArr χ (A.getD 2 #[]) = matAOfArr χ A 2 := by ext i j; simp [matOfArr, matAOfArr, get3]
  rw [hA0, hA1, hA2]
  simp only [T_mps, Fin.sum_univ_three, Matrix.transpose_add, Matrix.add_mulVec, Pi.add_apply]

/-- Verifies a `3 × 3` table `P` of precomputed `χ × χ` products `P[s][t] == A[s] * A[t]`. -/
def checkProdArr (χ : ℕ) (A : Array (Array (Array ℤ))) (P : Array (Array (Array (Array ℤ)))) : Bool :=
  allBelow 3 fun s =>
    let As := A.getD s #[]
    allBelow 3 fun t =>
      let At := A.getD t #[]
      let Pst := (P.getD s #[]).getD t #[]
      checkEqArr2 χ Pst (matMulEntry χ As At)

lemma matOfArr_prod_eq_of_check {χ : ℕ} {A : Array (Array (Array ℤ))} {P : Array (Array (Array (Array ℤ)))}
    (h : checkProdArr χ A P = true) (s t : Fin 3) :
    matOfArr χ ((P.getD s.1 #[]).getD t.1 #[]) = matAOfArr χ A s * matAOfArr χ A t := by
  have hst := allBelow_eq_true.mp (allBelow_eq_true.mp h s) t
  ext i j
  simp only [matOfArr, Matrix.of_apply]
  rw [get2_eq_of_checkEqArr2 hst i j, matMulEntry_cast_real]
  have hAs : matOfArr χ (A.getD s.1 #[]) = matAOfArr χ A s := by ext a b; simp [matOfArr, matAOfArr, get3]
  have hAt : matOfArr χ (A.getD t.1 #[]) = matAOfArr χ A t := by ext a b; simp [matOfArr, matAOfArr, get3]
  rw [hAs, hAt]

/-- Sparse zero-guarded `(2 * c_den) * (B_shifted_symm A (D_num/c_den) (a_num/c_den))ᵀ *ᵥ V`
entry evaluator using precomputed `P[s][t] = A_s * A_t` (zero intermediate array allocations!). -/
def applyBTransFromPEntry (χ : ℕ) (P : Array (Array (Array (Array ℤ))))
    (D_num a_num c_den : ℤ) (V : Array (Array ℤ)) (i j : ℕ) : ℤ :=
  let getP := fun s t => (P.getD s #[]).getD t #[]
  let msz : ℕ → ℤ := fun s => if s == 0 then 1 else if s == 1 then 0 else -1
  let diagSum := sumIntBelow 3 fun s =>
    let ms := msz s
    sumIntBelow 3 fun t =>
      let mt := msz t
      let c_st := 2 * c_den * (ms * mt) + D_num * (ms * ms + mt * mt) + 2 * a_num
      if c_st == 0 then 0 else c_st * kronTEntry χ (getP s t) (getP s t) V i j
  let offSum :=
    kronTEntry χ (getP 0 1) (getP 1 0) V i j + kronTEntry χ (getP 1 0) (getP 0 1) V i j +
    kronTEntry χ (getP 1 2) (getP 2 1) V i j + kronTEntry χ (getP 2 1) (getP 1 2) V i j +
    kronTEntry χ (getP 0 2) (getP 1 1) V i j + kronTEntry χ (getP 1 1) (getP 0 2) V i j +
    kronTEntry χ (getP 1 1) (getP 2 0) V i j + kronTEntry χ (getP 2 0) (getP 1 1) V i j
  diagSum + 2 * c_den * offSum

lemma applyBTransFromPEntry_cast_real {χ : ℕ} {A : Array (Array (Array ℤ))}
    {P : Array (Array (Array (Array ℤ)))} (hP : checkProdArr χ A P = true)
    (D_num a_num c_den : ℤ) (hc : (c_den : ℝ) ≠ 0) (V : Array (Array ℤ)) (p : Fin χ × Fin χ) :
    ((applyBTransFromPEntry χ P D_num a_num c_den V p.1.1 p.2.1 : ℤ) : ℝ) =
      ((2 * (c_den : ℝ)) •
        ((B_shifted_symm (matAOfArr χ A) ((D_num : ℝ) / (c_den : ℝ)) ((a_num : ℝ) / (c_den : ℝ)))ᵀ).mulVec
          (vecOfMat2 χ V)) p := by
  unfold applyBTransFromPEntry
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_ofNat]
  have hPeq : ∀ s t : Fin 3, matOfArr χ ((P.getD s.1 #[]).getD t.1 #[]) = matAOfArr χ A s * matAOfArr χ A t :=
    fun s t => matOfArr_prod_eq_of_check hP s t
  have hkr : ∀ s t s' t' : Fin 3,
      ((kronTEntry χ ((P.getD s.1 #[]).getD t.1 #[]) ((P.getD s'.1 #[]).getD t'.1 #[]) V p.1.1 p.2.1 : ℤ) : ℝ) =
        ((((matAOfArr χ A s * matAOfArr χ A t) ⊗ₖ (matAOfArr χ A s' * matAOfArr χ A t'))ᵀ).mulVec (vecOfMat2 χ V)) p :=
    fun s t s' t' => by rw [kronTEntry_cast_real, hPeq s t, hPeq s' t']
  have hdiag :
      ((sumIntBelow 3 (fun s =>
          let ms := if s == 0 then (1 : ℤ) else if s == 1 then 0 else -1
          sumIntBelow 3 fun t =>
            let mt := if t == 0 then (1 : ℤ) else if t == 1 then 0 else -1
            let c_st := 2 * c_den * (ms * mt) + D_num * (ms * ms + mt * mt) + 2 * a_num
            if c_st == 0 then 0 else
              c_st * kronTEntry χ ((P.getD s #[]).getD t #[]) ((P.getD s #[]).getD t #[]) V p.1.1 p.2.1) : ℤ) : ℝ) =
      ∑ s : Fin 3, ∑ t : Fin 3,
        (2 * (c_den : ℝ) * (m_sz s * m_sz t + ((D_num : ℝ) / (c_den : ℝ) / 2) * ((m_sz s) ^ 2 + (m_sz t) ^ 2) +
          (a_num : ℝ) / (c_den : ℝ))) *
          ((((matAOfArr χ A s * matAOfArr χ A t) ⊗ₖ (matAOfArr χ A s * matAOfArr χ A t))ᵀ).mulVec (vecOfMat2 χ V)) p := by
    rw [sumIntBelow_cast_real]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sumIntBelow_cast_real]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hms : ((if s.1 == 0 then (1 : ℤ) else if s.1 == 1 then 0 else -1 : ℤ) : ℝ) = m_sz s := by
      fin_cases s <;> simp [m_sz]
    have hmt : ((if t.1 == 0 then (1 : ℤ) else if t.1 == 1 then 0 else -1 : ℤ) : ℝ) = m_sz t := by
      fin_cases t <;> simp [m_sz]
    set c_st : ℤ := 2 * c_den * ((if s.1 == 0 then (1 : ℤ) else if s.1 == 1 then 0 else -1) *
        (if t.1 == 0 then (1 : ℤ) else if t.1 == 1 then 0 else -1)) +
      D_num * ((if s.1 == 0 then (1 : ℤ) else if s.1 == 1 then 0 else -1) *
          (if s.1 == 0 then (1 : ℤ) else if s.1 == 1 then 0 else -1) +
        (if t.1 == 0 then (1 : ℤ) else if t.1 == 1 then 0 else -1) *
          (if t.1 == 0 then (1 : ℤ) else if t.1 == 1 then 0 else -1)) + 2 * a_num
    have hc_eq : (c_st : ℝ) = 2 * (c_den : ℝ) * (m_sz s * m_sz t +
        ((D_num : ℝ) / (c_den : ℝ) / 2) * ((m_sz s) ^ 2 + (m_sz t) ^ 2) + (a_num : ℝ) / (c_den : ℝ)) := by
      dsimp only [c_st]; simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, hms, hmt]; field_simp [hc]
    change ((if c_st == 0 then 0 else
        c_st * kronTEntry χ ((P.getD s.1 #[]).getD t.1 #[]) ((P.getD s.1 #[]).getD t.1 #[]) V p.1.1 p.2.1 : ℤ) : ℝ) = _
    by_cases h0 : c_st = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, Int.cast_zero]
      rw [← hc_eq, h0, Int.cast_zero, zero_mul]
    · have hbf : (c_st == 0) = false := beq_false_of_ne h0
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.cast_mul]
      rw [hc_eq, hkr s t s t]
  rw [hdiag]
  have hkr' : ∀ s t s' t' : Fin 3,
      ((kronTEntry χ ((P.getD s.1 #[]).getD t.1 #[]) ((P.getD s'.1 #[]).getD t'.1 #[]) V p.1.1 p.2.1 : ℤ) : ℝ) =
        ((((matAOfArr χ A s * matAOfArr χ A t) ⊗ₖ (matAOfArr χ A s' * matAOfArr χ A t'))ᵀ).mulVec (vecOfMat2 χ V)) p := hkr
  have h01 := hkr' 0 1 1 0; have h10 := hkr' 1 0 0 1
  have h12 := hkr' 1 2 2 1; have h21 := hkr' 2 1 1 2
  have h02 := hkr' 0 2 1 1; have h11a := hkr' 1 1 0 2
  have h11b := hkr' 1 1 2 0; have h20 := hkr' 2 0 1 1
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h01 h10 h12 h21 h02 h11a h11b h20
  simp only [Int.cast_add]
  rw [h01, h10, h12, h21, h02, h11a, h11b, h20]
  rw [B_shifted_symm_eq_kron_sum]
  simp only [Matrix.transpose_add, Matrix.transpose_sum, Matrix.transpose_smul,
    Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.add_apply,
    Finset.sum_apply, smul_eq_mul]
  have hrew_sum : ∀ s : Fin 3,
      ∑ t : Fin 3, 2 * (c_den : ℝ) *
        ((m_sz s * m_sz t + (D_num : ℝ) / (c_den : ℝ) / 2 * (m_sz s ^ 2 + m_sz t ^ 2) + (a_num : ℝ) / (c_den : ℝ)) *
          ((((matAOfArr χ A s * matAOfArr χ A t) ⊗ₖ (matAOfArr χ A s * matAOfArr χ A t))ᵀ) *ᵥ vecOfMat2 χ V) p) =
      ∑ t : Fin 3, (2 * (c_den : ℝ) *
        (m_sz s * m_sz t + (D_num : ℝ) / (c_den : ℝ) / 2 * (m_sz s ^ 2 + m_sz t ^ 2) + (a_num : ℝ) / (c_den : ℝ))) *
          ((((matAOfArr χ A s * matAOfArr χ A t) ⊗ₖ (matAOfArr χ A s * matAOfArr χ A t))ᵀ) *ᵥ vecOfMat2 χ V) p :=
    fun s => Finset.sum_congr rfl fun t _ => by ring
  conv_rhs => rw [mul_add, Finset.mul_sum]
  simp_rw [Finset.mul_sum, hrew_sum]
  ring

lemma cbDiagInt_cast_real (D_num a_num c_den : ℤ) (hc_r : (0 : ℝ) < (c_den : ℝ))
    (m2n_arr : Array (Array ℤ)) :
    (cbDiagInt D_num a_num c_den m2n_arr : ℝ) =
      2 * (c_den : ℝ) * ∑ s : Fin 3, ∑ t : Fin 3,
        |m_sz s * m_sz t + ((D_num : ℝ) / (c_den : ℝ) / 2) * ((m_sz s) ^ 2 + (m_sz t) ^ 2) +
          (a_num : ℝ) / (c_den : ℝ)| * (get2 m2n_arr s.1 t.1 : ℝ) ^ 2 := by
  unfold cbDiagInt
  rw [sumIntBelow_cast_real, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sumIntBelow_cast_real, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hmsz : ∀ k : Fin 3, ((if k.1 == 0 then (1 : ℤ) else if k.1 == 1 then 0 else -1 : ℤ) : ℝ) = m_sz k := by
    intro k; fin_cases k <;> simp [m_sz]
  dsimp only
  rw [Int.cast_mul, cast_natAbs_real]
  set ms : ℤ := if s.1 == 0 then 1 else if s.1 == 1 then 0 else -1
  set mt : ℤ := if t.1 == 0 then 1 else if t.1 == 1 then 0 else -1
  have hcoeff_arg :
      ((2 * c_den * (ms * mt) + D_num * (ms * ms + mt * mt) + 2 * a_num : ℤ) : ℝ) =
      (2 * (c_den : ℝ)) *
        (m_sz s * m_sz t + ((D_num : ℝ) / (c_den : ℝ) / 2) * ((m_sz s) ^ 2 + (m_sz t) ^ 2) +
          (a_num : ℝ) / (c_den : ℝ)) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, ms, mt, hmsz]
    have h1 : 2 * (c_den : ℝ) * ((D_num : ℝ) / (c_den : ℝ) / 2) = (D_num : ℝ) := by
      field_simp [hc_r.ne']
    have h2 : 2 * (c_den : ℝ) * ((a_num : ℝ) / (c_den : ℝ)) = 2 * (a_num : ℝ) := by
      field_simp [hc_r.ne']
    linear_combination -((m_sz s) ^ 2 + (m_sz t) ^ 2) * h1 - h2
  rw [hcoeff_arg, abs_mul, abs_of_pos (by linarith : 0 < 2 * (c_den : ℝ))]
  simp only [Int.cast_mul, sq]
  ring

/-- **Soundness of `checkCBFactorized`**: proves `|xᵀ (simOfW w2 (B_shifted_symm A D a)) x| ≤ (CB_num/CB_den) ‖x‖^2`! -/
theorem simOfW_B_quad_le_of_checkCB {χ : ℕ} {A : Array (Array (Array ℤ))}
    {D_num a_num c_den : ℤ} {p_arr : Array ℤ} {m2n_arr : Array (Array ℤ)} {CB_num CB_den : ℤ}
    (hchk : checkCBFactorized χ A D_num a_num c_den p_arr m2n_arr CB_num CB_den = true)
    (w : Fin χ → ℝ) (hw : ∀ i, 0 < w i)
    (hW : ∀ p q, B_shifted_symm (matAOfArr χ A) ((D_num : ℝ) / (c_den : ℝ)) ((a_num : ℝ) / (c_den : ℝ)) p q *
        (w q.1 * w q.2) =
      (w p.1 * w p.2) *
        B_shifted_symm (matAOfArr χ A) ((D_num : ℝ) / (c_den : ℝ)) ((a_num : ℝ) / (c_den : ℝ)) q p)
    (x : Fin χ × Fin χ → ℝ) :
    |dotProduct x
      ((simOfW (fun p => w p.1 * w p.2)
        (B_shifted_symm (matAOfArr χ A) ((D_num : ℝ) / (c_den : ℝ)) ((a_num : ℝ) / (c_den : ℝ)))).mulVec x)| ≤
      ((CB_num : ℝ) / (CB_den : ℝ)) * dotProduct x x := by
  unfold checkCBFactorized at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hc_pos, hCBd_pos⟩, _⟩, hp_pos⟩, hm_rows⟩, hCB_ineq⟩
  have hc_r : (0 : ℝ) < (c_den : ℝ) := Int.cast_pos.mpr hc_pos
  have hCBd_r : (0 : ℝ) < (CB_den : ℝ) := Int.cast_pos.mpr hCBd_pos
  have hpr_raw : ∀ i : Fin χ, 0 < (get1 p_arr i.1 : ℝ) := fun i => by
    have := allBelow_eq_true.mp hp_pos i
    simp only [decide_eq_true_eq] at this
    exact Int.cast_pos.mpr this
  have hm2r_raw : ∀ (s t : Fin 3) (i : Fin χ),
      ∑ j : Fin χ, |(matAOfArr χ A s * matAOfArr χ A t) i j| * (get1 p_arr j.1 : ℝ) ≤
        (get2 m2n_arr s.1 t.1 : ℝ) * (get1 p_arr i.1 : ℝ) := by
    intro s t i
    have hst := allBelow_eq_true.mp (allBelow_eq_true.mp hm_rows s) t
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
    have hi := allBelow_eq_true.mp hst.2 i
    simp only [decide_eq_true_eq] at hi
    have hi_r : ((sumIntBelow χ (fun j => (Int.natAbs (matMulEntry χ (A.getD s.1 #[]) (A.getD t.1 #[]) i.1 j) : ℤ) * get1 p_arr j) : ℤ) : ℝ) ≤
        (get2 m2n_arr s.1 t.1 : ℝ) * (get1 p_arr i.1 : ℝ) := by
      have hcast := Int.cast_le (R := ℝ).mpr hi
      simpa only [Int.cast_mul] using hcast
    rw [sumIntBelow_cast_real] at hi_r
    have hAs : matOfArr χ (A.getD s.1 #[]) = matAOfArr χ A s := by ext a b; simp [matOfArr, matAOfArr, get3]
    have hAt : matOfArr χ (A.getD t.1 #[]) = matAOfArr χ A t := by ext a b; simp [matOfArr, matAOfArr, get3]
    have heq : (∑ j : Fin χ, (((Int.natAbs (matMulEntry χ (A.getD s.1 #[]) (A.getD t.1 #[]) i.1 j.1) : ℤ) * get1 p_arr j.1 : ℤ) : ℝ)) =
        ∑ j : Fin χ, |(matAOfArr χ A s * matAOfArr χ A t) i j| * (get1 p_arr j.1 : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul, cast_natAbs_real, matMulEntry_cast_real, hAs, hAt]
    rw [heq] at hi_r
    exact hi_r
  have hCB_int_r : (CB_den : ℝ) * ((cbDiagInt D_num a_num c_den m2n_arr : ℝ) +
      2 * (c_den : ℝ) * (cbOffInt m2n_arr : ℝ)) ≤ 2 * (c_den : ℝ) * (CB_num : ℝ) := by
    have hcast : ((CB_den * (cbDiagInt D_num a_num c_den m2n_arr + 2 * c_den * cbOffInt m2n_arr) : ℤ) : ℝ) ≤
        ((2 * c_den * CB_num : ℤ) : ℝ) := Int.cast_le.mpr hCB_ineq
    simp only [Int.cast_mul, Int.cast_add, Int.cast_ofNat] at hcast
    exact hcast
  set D_sum : ℝ := ∑ s : Fin 3, ∑ t : Fin 3,
      |m_sz s * m_sz t + ((D_num : ℝ) / (c_den : ℝ) / 2) * ((m_sz s) ^ 2 + (m_sz t) ^ 2) +
        (a_num : ℝ) / (c_den : ℝ)| * (get2 m2n_arr s.1 t.1 : ℝ) ^ 2
  set O_sum : ℝ := 2 * ((get2 m2n_arr 0 1 : ℝ) * (get2 m2n_arr 1 0 : ℝ) +
      (get2 m2n_arr 1 2 : ℝ) * (get2 m2n_arr 2 1 : ℝ) +
      (get2 m2n_arr 0 2 : ℝ) * (get2 m2n_arr 1 1 : ℝ) +
      (get2 m2n_arr 1 1 : ℝ) * (get2 m2n_arr 2 0 : ℝ))
  have hoff_eq : (cbOffInt m2n_arr : ℝ) = O_sum := by
    simp [cbOffInt, O_sum]
  have hdiag_eq : (cbDiagInt D_num a_num c_den m2n_arr : ℝ) = 2 * (c_den : ℝ) * D_sum :=
    cbDiagInt_cast_real D_num a_num c_den hc_r m2n_arr
  have hCB_le : D_sum + O_sum ≤ (CB_num : ℝ) / (CB_den : ℝ) := by
    rw [hdiag_eq, hoff_eq] at hCB_int_r
    rw [le_div_iff₀ hCBd_r]
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * (c_den : ℝ) by linarith)
    linarith only [hCB_int_r]
  have hwrap : ∀ (pr : Fin χ → ℝ) (hpr : ∀ i, 0 < pr i) (m2r : Fin 3 → Fin 3 → ℝ)
      (hm2r : ∀ s t i, ∑ j : Fin χ, |(matAOfArr χ A s * matAOfArr χ A t) i j| * pr j ≤ m2r s t * pr i)
      (hCB : (∑ s : Fin 3, ∑ t : Fin 3,
          |m_sz s * m_sz t + ((D_num : ℝ) / (c_den : ℝ) / 2) * ((m_sz s) ^ 2 + (m_sz t) ^ 2) +
            (a_num : ℝ) / (c_den : ℝ)| * (m2r s t) ^ 2) +
        2 * (m2r 0 1 * m2r 1 0 + m2r 1 2 * m2r 2 1 + m2r 0 2 * m2r 1 1 + m2r 1 1 * m2r 2 0) ≤
        (CB_num : ℝ) / (CB_den : ℝ)),
      |dotProduct x
        ((simOfW (fun p => w p.1 * w p.2)
          (B_shifted_symm (matAOfArr χ A) ((D_num : ℝ) / (c_den : ℝ)) ((a_num : ℝ) / (c_den : ℝ)))).mulVec x)| ≤
        ((CB_num : ℝ) / (CB_den : ℝ)) * dotProduct x x := by
    intro pr hpr m2r hm2r hCB
    refine simOfW_quad_le_of_rowsum (fun p => w p.1 * w p.2) (fun p => pr p.1 * pr p.2)
      (fun p => mul_pos (hw p.1) (hw p.2)) (fun p => mul_pos (hpr p.1) (hpr p.2))
      (B_shifted_symm (matAOfArr χ A) ((D_num : ℝ) / (c_den : ℝ)) ((a_num : ℝ) / (c_den : ℝ))) hW ?_ x
    intro q_idx
    refine (B_shifted_symm_rowsum_bound (matAOfArr χ A) ((D_num : ℝ) / (c_den : ℝ))
      ((a_num : ℝ) / (c_den : ℝ)) pr hpr m2r hm2r q_idx).trans ?_
    exact mul_le_mul_of_nonneg_right hCB (mul_pos (hpr q_idx.1) (hpr q_idx.2)).le
  exact hwrap (fun i => (get1 p_arr i.1 : ℝ)) hpr_raw (fun s t => (get2 m2n_arr s.1 t.1 : ℝ)) hm2r_raw hCB_le

/-! ## Section 3: One-Call Reflection-Symmetric MPS Certificate (`W = I, r_neg = 0`, arbitrary `D`) -/

/-- Compact pure-integer certificate for a reflection-symmetric (`A_1 = A_1ᵀ`, `A_0 = -A_2ᵀ`)
periodic spin-1 MPS with `W = I` and `r_neg = 0`, discharging concrete `H_spin1 L hn D rotI`
variational energy upper bounds for all even `L ≥ L₀`. -/
structure SymmMPSCert where
  χ : ℕ
  L₀ : ℕ
  D_num : ℤ
  a_num : ℤ
  c_den : ℤ
  A : Array (Array (Array ℤ))
  p_arr : Array ℤ
  m2n_arr : Array (Array ℤ)
  CB_num : ℤ
  CB_den : ℤ
  q_num : ℤ
  q_den : ℤ
  μ0_num : ℤ
  μ0_den : ℤ
  ε0_num : ℤ
  ε0_den : ℤ
  b0_num : ℤ
  b0_den : ℤ
  b0eff_num : ℤ
  b0eff_den : ℤ
  normBv0_num : ℤ
  normBv0_den : ℤ
  F2_num : ℤ
  F2_den : ℤ
  v0 : Array (Array ℤ)
  sc_plus : ℤ
  sc_minus : ℤ
  L_plus : Array (Array ℤ)
  L_minus : Array (Array ℤ)

/-- Stage 1: basic positivity & reflection-symmetry checks for `SymmMPSCert`. -/
def checkSymmMPSHeader (c : SymmMPSCert) : Bool :=
  let χ := c.χ
  let A0 := c.A.getD 0 #[]
  let A1 := c.A.getD 1 #[]
  let A2 := c.A.getD 2 #[]
  decide (0 < χ) && decide (4 ≤ c.L₀) &&
  decide (0 < c.c_den) && decide (0 < c.q_den) && decide (0 < c.q_num) &&
  decide (0 < c.μ0_den) && decide (0 < c.ε0_den) && decide (0 ≤ c.ε0_num) &&
  decide (0 < c.b0_den) && decide (0 < c.b0_num) &&
  decide (0 < c.b0eff_den) && decide (0 < c.b0eff_num) &&
  decide (0 < c.normBv0_den) && decide (0 ≤ c.normBv0_num) &&
  decide (0 < c.F2_den) && decide (0 ≤ c.F2_num) &&
  decide (0 < c.sc_plus) && decide (0 < c.sc_minus) &&
  decide (c.q_num * c.μ0_den < c.μ0_num * c.q_den) &&
  decide (c.ε0_num * c.μ0_den * c.q_den < (c.μ0_num * c.q_den - c.q_num * c.μ0_den) * c.ε0_den) &&
  allBelow χ (fun i => allBelow χ fun j =>
    decide (get2 A1 i j == get2 A1 j i) && decide (get2 A0 i j == -get2 A2 j i))

/-- Stage 2: singlet Rayleigh, residual, energy & spectral-envelope checks for `SymmMPSCert`. -/
def checkSymmMPSSinglet (c : SymmMPSCert) : Bool :=
  let χ := c.χ
  let N0 := sumIntBelow χ fun i => sumIntBelow χ fun j => let v := get2 c.v0 i j; v * v
  let TV0 := applyTTransInt χ c.A c.v0
  let vTv := sumIntBelow χ fun i => sumIntBelow χ fun j => get2 c.v0 i j * get2 TV0 i j
  let res0_num := sumIntBelow χ fun i => sumIntBelow χ fun j =>
    let r := c.μ0_den * get2 TV0 i j - c.μ0_num * get2 c.v0 i j; r * r
  let BV0 := applyBTransScaledInt χ c.A c.D_num c.a_num c.c_den c.v0
  let vBv := sumIntBelow χ fun i => sumIntBelow χ fun j => get2 c.v0 i j * get2 BV0 i j
  let BvSq := sumIntBelow χ fun i => sumIntBelow χ fun j => let x := get2 BV0 i j; x * x
  let qQ : ℚ := (c.q_num : ℚ) / (c.q_den : ℚ)
  let μ0Q : ℚ := (c.μ0_num : ℚ) / (c.μ0_den : ℚ)
  let ε0Q : ℚ := (c.ε0_num : ℚ) / (c.ε0_den : ℚ)
  let b0Q : ℚ := (c.b0_num : ℚ) / (c.b0_den : ℚ)
  let b0eQ : ℚ := (c.b0eff_num : ℚ) / (c.b0eff_den : ℚ)
  let nBvQ : ℚ := (c.normBv0_num : ℚ) / (c.normBv0_den : ℚ)
  let CBQ : ℚ := (c.CB_num : ℚ) / (c.CB_den : ℚ)
  let F2Q : ℚ := (c.F2_num : ℚ) / (c.F2_den : ℚ)
  let δ0Q : ℚ := ε0Q / (μ0Q - qQ)
  let trT2 : ℚ := (traceT2Int χ c.A : ℚ)
  decide (0 < N0) &&
  decide (c.μ0_num * N0 ≤ c.μ0_den * vTv) &&
  decide (res0_num * c.ε0_den * c.ε0_den ≤ c.ε0_num * c.ε0_num * N0 * c.μ0_den * c.μ0_den) &&
  decide (vBv * c.b0_den ≤ -c.b0_num * (2 * c.c_den) * N0) &&
  decide (BvSq * c.normBv0_den * c.normBv0_den ≤ c.normBv0_num * c.normBv0_num * (4 * c.c_den * c.c_den) * N0) &&
  decide (2 * δ0Q * nBvQ + δ0Q ^ 2 * (CBQ + b0Q) ≤ b0Q - b0eQ) &&
  decide (trT2 - μ0Q ^ 2 ≤ F2Q) &&
  decide (CBQ * F2Q * qQ ^ (c.L₀ - 4) ≤ b0eQ * μ0Q ^ (c.L₀ - 2))

/-- Stage 3: deflated `d × d` Cholesky + Gershgorin PSD checks for `SymmMPSCert`. -/
def checkSymmMPSDeflation (c : SymmMPSCert) : Bool :=
  let χ := c.χ
  let d := χ * χ
  let A0 := c.A.getD 0 #[]
  let A1 := c.A.getD 1 #[]
  let A2 := c.A.getD 2 #[]
  forceInt (sumIntBelow χ fun i => sumIntBelow χ fun j => let v := get2 c.v0 i j; v * v) fun N0 =>
  forceInt (c.q_den * c.μ0_den * N0) fun denTot =>
  let tEntry := fun (p q : ℕ) =>
    let p1 := p / χ; let p2 := p % χ
    let q1 := q / χ; let q2 := q % χ
    get2 A0 p1 q1 * get2 A0 p2 q2 + get2 A1 p1 q1 * get2 A1 p2 q2 + get2 A2 p1 q1 * get2 A2 p2 q2
  let vEntry := fun (p : ℕ) => get2 c.v0 (p / χ) (p % χ)
  let aPlus := fun (p q : ℕ) =>
    let qTerm := if p == q then c.q_num * c.μ0_den * N0 else 0
    let tTerm := -tEntry p q * c.q_den * c.μ0_den * N0
    let rTerm := c.μ0_num * c.q_den * vEntry p * vEntry q
    roundDiv (c.sc_plus * (qTerm + tTerm + rTerm)) denTot
  let aMinus := fun (p q : ℕ) =>
    let qTerm := if p == q then c.q_num * c.μ0_den * N0 else 0
    let tTerm := tEntry p q * c.q_den * c.μ0_den * N0
    let rTerm := -c.μ0_num * c.q_den * vEntry p * vEntry q
    roundDiv (c.sc_minus * (qTerm + tTerm + rTerm)) denTot
  checkCholFn d aPlus c.L_plus (d : ℤ) &&
  checkCholFn d aMinus c.L_minus (d : ℤ)

/-- Pure-kernel executable verifier for `SymmMPSCert` (zero `native_decide`, zero `ℚ` in `O(d^3)`). -/
def checkSymmMPSCert (c : SymmMPSCert) : Bool :=
  checkSymmMPSHeader c &&
  checkCBFactorized c.χ c.A c.D_num c.a_num c.c_den c.p_arr c.m2n_arr c.CB_num c.CB_den &&
  checkSymmMPSSinglet c &&
  checkSymmMPSDeflation c

lemma checkSymmMPSCert_L0_ge_4 {c : SymmMPSCert} (hchk : checkSymmMPSCert c = true) : 4 ≤ c.L₀ := by
  unfold checkSymmMPSCert checkSymmMPSHeader at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact hchk.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

set_option maxHeartbeats 800000 in
/-- **End-to-End Reflection-Symmetric MPS Variational Theorem**:
if `checkSymmMPSCert c = true`, then for EVERY even `L ≥ c.L₀`, there exists a real Cartesian
variational witness `ψ` on concrete `H_spin1 L hn (D_num / c_den) rotI` achieving energy per site
`≤ -a_num / c_den`! -/
theorem exists_real_cart_rayleigh_of_symmMPSCert (c : SymmMPSCert)
    (hchk : checkSymmMPSCert c = true) :
    ∀ {L : ℕ}, Even L → (hL_ge : c.L₀ ≤ L) →
      ∃ ψ : Spin1Cfg L → ℝ, 0 < dotProduct ψ ψ ∧
        dotProduct ψ ((H_spin1 L (by have := checkSymmMPSCert_L0_ge_4 hchk; omega)
          ((c.D_num : ℝ) / (c.c_den : ℝ)) rotI).mulVec ψ) +
          (((c.a_num : ℝ) / (c.c_den : ℝ)) * (L : ℝ)) * dotProduct ψ ψ ≤ 0 := by
  unfold checkSymmMPSCert at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hhdr, hCB_chk⟩, hsing⟩, hdefl⟩
  unfold checkSymmMPSHeader at hhdr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hχ_pos, hL0_4⟩, hc_pos⟩, hqd_pos⟩, hqn_pos⟩,
    hμd_pos⟩, hεd_pos⟩, hεn_nn⟩, hb0d_pos⟩, hb0n_pos⟩, hb0ed_pos⟩, hb0en_pos⟩,
    hnBvd_pos⟩, hnBvn_nn⟩, hF2d_pos⟩, hF2n_nn⟩, hscp_pos⟩, hscm_pos⟩,
    hq_lt_μ⟩, hε_lt_gap⟩, hAsymm⟩
  unfold checkSymmMPSSinglet at hsing
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsing
  rcases hsing with ⟨⟨⟨⟨⟨⟨⟨hN0_pos, hrayT⟩, hres0⟩, hrayB⟩, hBvSq⟩, hpert⟩, hF2_chk⟩, henv_chk⟩
  unfold checkSymmMPSDeflation at hdefl
  simp only [forceInt_eq, Bool.and_eq_true] at hdefl
  rcases hdefl with ⟨hcholP, hcholM⟩
  let χ := c.χ
  let d := χ * χ
  let Am := matAOfArr χ c.A
  let D_r : ℝ := (c.D_num : ℝ) / (c.c_den : ℝ)
  let a_r : ℝ := (c.a_num : ℝ) / (c.c_den : ℝ)
  have hc_r : (0 : ℝ) < (c.c_den : ℝ) := by exact_mod_cast hc_pos
  have hqd_r : (0 : ℝ) < (c.q_den : ℝ) := by exact_mod_cast hqd_pos
  have hμd_r : (0 : ℝ) < (c.μ0_den : ℝ) := by exact_mod_cast hμd_pos
  have hεd_r : (0 : ℝ) < (c.ε0_den : ℝ) := by exact_mod_cast hεd_pos
  have hb0d_r : (0 : ℝ) < (c.b0_den : ℝ) := by exact_mod_cast hb0d_pos
  have hb0ed_r : (0 : ℝ) < (c.b0eff_den : ℝ) := by exact_mod_cast hb0ed_pos
  have hnBvd_r : (0 : ℝ) < (c.normBv0_den : ℝ) := by exact_mod_cast hnBvd_pos
  have hF2d_r : (0 : ℝ) < (c.F2_den : ℝ) := by exact_mod_cast hF2d_pos
  -- 1. Symmetry of `T_mps Am` and `B_shifted_symm Am D_r a_r` from `wSymm_of_A_rel` with `w = 1`
  have hA_rel := wSymm_of_A_rel Am (fun _ => (1 : ℝ))
    (fun i j => by
      have h := allBelow_eq_true.mp (allBelow_eq_true.mp hAsymm i) j
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have h1 : (get2 (c.A.getD 1 #[]) i.1 j.1 : ℝ) = (get2 (c.A.getD 1 #[]) j.1 i.1 : ℝ) := by
        exact_mod_cast h.1
      simpa [Am, matAOfArr, get3] using h1)
    (fun i j => by
      have h := allBelow_eq_true.mp (allBelow_eq_true.mp hAsymm i) j
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have h02 : (get2 (c.A.getD 0 #[]) i.1 j.1 : ℝ) = -(get2 (c.A.getD 2 #[]) j.1 i.1 : ℝ) := by
        exact_mod_cast h.2
      simpa [Am, matAOfArr, get3] using h02)
  have hT_symm : (T_mps Am)ᵀ = T_mps Am := by
    ext p q; have := hA_rel.1 q p; simpa using this
  have hT_herm : (T_mps Am).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hT_symm
  have hB_symm : (B_shifted_symm Am D_r a_r)ᵀ = B_shifted_symm Am D_r a_r := by
    ext p q; have := hA_rel.2 D_r a_r q p; simpa using this
  have hsim1 : ∀ M : Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ,
      simOfW (fun _ => (1 : ℝ) * 1) M = M := fun M => by
    ext p q; simp [simOfW]
  -- 2. `C_B` operator-norm bound
  have hCB_op : ∀ x : Fin χ × Fin χ → ℝ,
      |dotProduct x ((B_shifted_symm Am D_r a_r).mulVec x)| ≤
        ((c.CB_num : ℝ) / (c.CB_den : ℝ)) * dotProduct x x := fun x => by
    have h := simOfW_B_quad_le_of_checkCB hCB_chk (fun _ => (1 : ℝ)) (fun _ => by norm_num)
      (hA_rel.2 D_r a_r) x
    rwa [hsim1] at h
  have hCB_nn : (0 : ℝ) ≤ (c.CB_num : ℝ) / (c.CB_den : ℝ) := by
    unfold checkCBFactorized at hCB_chk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCB_chk
    have h1 : (0 : ℝ) ≤ (c.CB_num : ℝ) := by exact_mod_cast hCB_chk.1.1.1.2
    have h2 : (0 : ℝ) < (c.CB_den : ℝ) := by exact_mod_cast hCB_chk.1.1.1.1.2
    exact div_nonneg h1 h2.le
  -- 3. Normalized singlet vector `v0_unit`
  set N0 : ℤ := sumIntBelow χ fun i => sumIntBelow χ fun j => let v := get2 c.v0 i j; v * v
  have hN0_r : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast hN0_pos
  have hN0_eq : dotProduct (vecOfMat2 χ c.v0) (vecOfMat2 χ c.v0) = (N0 : ℝ) := by
    simp only [N0, dotProduct, Fintype.sum_prod_type, vecOfMat2]
    rw [sumIntBelow_cast_real]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sumIntBelow_cast_real]
    refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
  let sN := Real.sqrt (N0 : ℝ)
  have hsN_pos : 0 < sN := Real.sqrt_pos.mpr hN0_r
  have hsN2 : sN ^ 2 = (N0 : ℝ) := Real.sq_sqrt hN0_r.le
  let v0_u : Fin χ × Fin χ → ℝ := fun p => vecOfMat2 χ c.v0 p / sN
  have hv0_unit : dotProduct v0_u v0_u = 1 := by
    have h1 : dotProduct v0_u v0_u = dotProduct (vecOfMat2 χ c.v0) (vecOfMat2 χ c.v0) / sN ^ 2 := by
      simp only [dotProduct, v0_u, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [h1, hN0_eq, hsN2, div_self hN0_r.ne']
  have hdot2 : ∀ X Y : Array (Array ℤ),
      ((sumIntBelow χ (fun i => sumIntBelow χ (fun j => get2 X i j * get2 Y i j)) : ℤ) : ℝ) =
        dotProduct (vecOfMat2 χ X) (vecOfMat2 χ Y) := fun X Y => by
    simp only [dotProduct, Fintype.sum_prod_type, vecOfMat2]
    rw [sumIntBelow_cast_real]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sumIntBelow_cast_real]
    refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
  let q_r : ℝ := (c.q_num : ℝ) / (c.q_den : ℝ)
  let μ0_r : ℝ := (c.μ0_num : ℝ) / (c.μ0_den : ℝ)
  let ε0_r : ℝ := (c.ε0_num : ℝ) / (c.ε0_den : ℝ)
  let b0_r : ℝ := (c.b0_num : ℝ) / (c.b0_den : ℝ)
  let b0e_r : ℝ := (c.b0eff_num : ℝ) / (c.b0eff_den : ℝ)
  let nBv_r : ℝ := (c.normBv0_num : ℝ) / (c.normBv0_den : ℝ)
  let CB_r : ℝ := (c.CB_num : ℝ) / (c.CB_den : ℝ)
  let F2_r : ℝ := (c.F2_num : ℝ) / (c.F2_den : ℝ)
  have hTV0_eq : vecOfMat2 χ (applyTTransInt χ c.A c.v0) = (T_mps Am).mulVec (vecOfMat2 χ c.v0) := by
    rw [vecOfMat2_applyTTransInt, hT_symm]
  have hBV0_eq : vecOfMat2 χ (applyBTransScaledInt χ c.A c.D_num c.a_num c.c_den c.v0) =
      (2 * (c.c_den : ℝ)) • (B_shifted_symm Am D_r a_r).mulVec (vecOfMat2 χ c.v0) := by
    rw [vecOfMat2_applyBTransScaledInt _ _ _ _ _ hc_r.ne', hB_symm]
  -- 4. Singlet Rayleigh, residual, `B` Rayleigh, and `‖B v0‖`
  have hv0_ray_ge : μ0_r ≤ dotProduct v0_u ((T_mps Am).mulVec v0_u) := by
    have hmul : (T_mps Am).mulVec v0_u = sN⁻¹ • (T_mps Am).mulVec (vecOfMat2 χ c.v0) := by
      have : v0_u = sN⁻¹ • vecOfMat2 χ c.v0 := by funext p; simp [v0_u, div_eq_inv_mul]
      rw [this, Matrix.mulVec_smul]
    have hdot_u : dotProduct v0_u ((T_mps Am).mulVec v0_u) =
        dotProduct (vecOfMat2 χ c.v0) ((T_mps Am).mulVec (vecOfMat2 χ c.v0)) / (N0 : ℝ) := by
      have hv_eq : v0_u = sN⁻¹ • vecOfMat2 χ c.v0 := by funext p; simp [v0_u, div_eq_inv_mul]
      rw [hmul, hv_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      field_simp [hsN_pos.ne', hN0_r.ne']
      rw [hsN2]; ring
    rw [hdot_u, ← hTV0_eq, ← hdot2]
    have hr : (c.μ0_num : ℝ) * (N0 : ℝ) ≤ (c.μ0_den : ℝ) *
        ((sumIntBelow χ (fun i => sumIntBelow χ (fun j =>
          get2 c.v0 i j * get2 (applyTTransInt χ c.A c.v0) i j)) : ℤ) : ℝ) := by exact_mod_cast hrayT
    dsimp [μ0_r]
    rw [div_le_div_iff₀ hμd_r hN0_r]; linarith
  have hr0 : dotProduct ((T_mps Am).mulVec v0_u - μ0_r • v0_u) ((T_mps Am).mulVec v0_u - μ0_r • v0_u) ≤ ε0_r ^ 2 := by
    have hvec : (T_mps Am).mulVec v0_u - μ0_r • v0_u =
        (sN * (c.μ0_den : ℝ))⁻¹ •
          ((c.μ0_den : ℝ) • vecOfMat2 χ (applyTTransInt χ c.A c.v0) - (c.μ0_num : ℝ) • vecOfMat2 χ c.v0) := by
      funext p
      have h1 : ((T_mps Am).mulVec v0_u) p = ((T_mps Am).mulVec (vecOfMat2 χ c.v0)) p / sN := by
        have : v0_u = sN⁻¹ • vecOfMat2 χ c.v0 := by funext q; simp [v0_u, div_eq_inv_mul]
        rw [this, Matrix.mulVec_smul]; simp [div_eq_inv_mul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, ← hTV0_eq, v0_u, μ0_r]
      field_simp [hsN_pos.ne', hμd_r.ne']
    rw [hvec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsum_eq : dotProduct
        ((c.μ0_den : ℝ) • vecOfMat2 χ (applyTTransInt χ c.A c.v0) - (c.μ0_num : ℝ) • vecOfMat2 χ c.v0)
        ((c.μ0_den : ℝ) • vecOfMat2 χ (applyTTransInt χ c.A c.v0) - (c.μ0_num : ℝ) • vecOfMat2 χ c.v0) =
        ((sumIntBelow χ (fun i => sumIntBelow χ (fun j =>
          let r := c.μ0_den * get2 (applyTTransInt χ c.A c.v0) i j - c.μ0_num * get2 c.v0 i j; r * r)) : ℤ) : ℝ) := by
      simp only [dotProduct, Fintype.sum_prod_type, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecOfMat2]
      rw [sumIntBelow_cast_real]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sumIntBelow_cast_real]
      refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
    rw [hsum_eq]
    have hr : ((sumIntBelow χ (fun i => sumIntBelow χ (fun j =>
        let r := c.μ0_den * get2 (applyTTransInt χ c.A c.v0) i j - c.μ0_num * get2 c.v0 i j; r * r)) : ℤ) : ℝ) *
        (c.ε0_den : ℝ) * (c.ε0_den : ℝ) ≤
        (c.ε0_num : ℝ) * (c.ε0_num : ℝ) * (N0 : ℝ) * (c.μ0_den : ℝ) * (c.μ0_den : ℝ) := by
      exact_mod_cast hres0
    have hden_eq : (sN * (c.μ0_den : ℝ)) ^ 2 = (N0 : ℝ) * (c.μ0_den : ℝ) ^ 2 := by rw [mul_pow, hsN2]
    have hmul_inv : (sN * (c.μ0_den : ℝ))⁻¹ * ((sN * (c.μ0_den : ℝ))⁻¹ *
        ((sumIntBelow χ (fun i => sumIntBelow χ (fun j =>
          let r := c.μ0_den * get2 (applyTTransInt χ c.A c.v0) i j - c.μ0_num * get2 c.v0 i j; r * r)) : ℤ) : ℝ)) =
        ((sumIntBelow χ (fun i => sumIntBelow χ (fun j =>
          let r := c.μ0_den * get2 (applyTTransInt χ c.A c.v0) i j - c.μ0_num * get2 c.v0 i j; r * r)) : ℤ) : ℝ) /
          ((N0 : ℝ) * (c.μ0_den : ℝ) ^ 2) := by
      rw [← hden_eq]; field_simp [hsN_pos.ne', hμd_r.ne']
    rw [hmul_inv]
    dsimp [ε0_r]
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hB_v0 : dotProduct v0_u ((B_shifted_symm Am D_r a_r).mulVec v0_u) ≤ -b0_r := by
    have hv_eq : v0_u = sN⁻¹ • vecOfMat2 χ c.v0 := by funext p; simp [v0_u, div_eq_inv_mul]
    have hdot_u : dotProduct v0_u ((B_shifted_symm Am D_r a_r).mulVec v0_u) =
        dotProduct (vecOfMat2 χ c.v0) (vecOfMat2 χ (applyBTransScaledInt χ c.A c.D_num c.a_num c.c_den c.v0)) /
          (2 * (c.c_den : ℝ) * (N0 : ℝ)) := by
      rw [hBV0_eq, hv_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp [hsN_pos.ne', hc_r.ne', hN0_r.ne']
      rw [hsN2]; ring
    rw [hdot_u, ← hdot2]
    have hr : ((sumIntBelow χ (fun i => sumIntBelow χ (fun j =>
        get2 c.v0 i j * get2 (applyBTransScaledInt χ c.A c.D_num c.a_num c.c_den c.v0) i j)) : ℤ) : ℝ) *
        (c.b0_den : ℝ) ≤
        -(c.b0_num : ℝ) * (2 * (c.c_den : ℝ)) * (N0 : ℝ) := by exact_mod_cast hrayB
    dsimp [b0_r]
    rw [← neg_div, div_le_div_iff₀ (by positivity) hb0d_r]; linarith
  have hBv0_norm : dotProduct ((B_shifted_symm Am D_r a_r).mulVec v0_u)
      ((B_shifted_symm Am D_r a_r).mulVec v0_u) ≤ nBv_r ^ 2 := by
    have hv_eq : v0_u = sN⁻¹ • vecOfMat2 χ c.v0 := by funext p; simp [v0_u, div_eq_inv_mul]
    have hdot_u : dotProduct ((B_shifted_symm Am D_r a_r).mulVec v0_u)
        ((B_shifted_symm Am D_r a_r).mulVec v0_u) =
        dotProduct (vecOfMat2 χ (applyBTransScaledInt χ c.A c.D_num c.a_num c.c_den c.v0))
          (vecOfMat2 χ (applyBTransScaledInt χ c.A c.D_num c.a_num c.c_den c.v0)) /
          (4 * (c.c_den : ℝ) ^ 2 * (N0 : ℝ)) := by
      rw [hBV0_eq, hv_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp [hsN_pos.ne', hc_r.ne', hN0_r.ne']
      rw [hsN2]; ring
    rw [hdot_u, ← hdot2]
    have hr : ((sumIntBelow χ (fun i => sumIntBelow χ (fun j =>
        let x := get2 (applyBTransScaledInt χ c.A c.D_num c.a_num c.c_den c.v0) i j; x * x)) : ℤ) : ℝ) *
        (c.normBv0_den : ℝ) * (c.normBv0_den : ℝ) ≤
        (c.normBv0_num : ℝ) * (c.normBv0_num : ℝ) * (4 * (c.c_den : ℝ) * (c.c_den : ℝ)) * (N0 : ℝ) := by
      exact_mod_cast hBvSq
    dsimp [nBv_r]
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- 5. Deflated operator bound `|xᵀ (T - μ0 v0_u v0_uᵀ) x| ≤ q ‖x‖^2` via `psd_of_checkCholFn`!
  let eFin : Fin d ≃ Fin χ × Fin χ :=
    { toFun := fun p => (⟨p.1 / χ, Nat.div_lt_of_lt_mul (by simp [d])⟩,
                         ⟨p.1 % χ, Nat.mod_lt _ hχ_pos⟩)
      invFun := fun pq => ⟨pq.1.1 * χ + pq.2.1, by
        have h1 := pq.1.2; have h2 := pq.2.2
        calc pq.1.1 * χ + pq.2.1 < pq.1.1 * χ + χ := Nat.add_lt_add_left h2 _
          _ = (pq.1.1 + 1) * χ := by ring
          _ ≤ χ * χ := Nat.mul_le_mul_right χ h1⟩
      left_inv := fun p => Fin.ext (Nat.div_add_mod' p.1 χ)
      right_inv := fun ⟨a, b⟩ => Prod.ext
        (Fin.ext (by dsimp; rw [mul_comm a.1 χ, Nat.mul_add_div hχ_pos, Nat.div_eq_of_lt b.2, add_zero]))
        (Fin.ext (by dsimp; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.2])) }
  have hS_def : ∀ x : Fin χ × Fin χ → ℝ,
      |dotProduct x ((T_mps Am).mulVec x) - μ0_r * (dotProduct v0_u x) ^ 2 -
        ∑ m : Fin 0, (-q_r - 1) * (dotProduct (Fin.elim0 m) x) ^ 2| ≤ q_r * dotProduct x x := by
    intro x
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    let xf : Fin d → ℝ := fun p => x (eFin p)
    have hT_entry : ∀ p q : Fin d,
        T_mps Am (eFin p) (eFin q) =
          ((get2 (c.A.getD 0 #[]) (p.1 / χ) (q.1 / χ) * get2 (c.A.getD 0 #[]) (p.1 % χ) (q.1 % χ) +
            get2 (c.A.getD 1 #[]) (p.1 / χ) (q.1 / χ) * get2 (c.A.getD 1 #[]) (p.1 % χ) (q.1 % χ) +
            get2 (c.A.getD 2 #[]) (p.1 / χ) (q.1 / χ) * get2 (c.A.getD 2 #[]) (p.1 % χ) (q.1 % χ) : ℤ) : ℝ) := by
      intro p q
      simp [T_mps, Fin.sum_univ_three, Am, matAOfArr, eFin, get3, Matrix.kroneckerMap_apply]
    have hv_entry : ∀ p : Fin d, v0_u (eFin p) = (get2 c.v0 (p.1 / χ) (p.1 % χ) : ℝ) / sN := fun p => by
      simp [v0_u, vecOfMat2, eFin]
    let Mp : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun p q =>
      (if p = q then q_r else 0) - T_mps Am (eFin p) (eFin q) + μ0_r * (v0_u (eFin p) * v0_u (eFin q))
    let Mm : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun p q =>
      (if p = q then q_r else 0) + T_mps Am (eFin p) (eFin q) - μ0_r * (v0_u (eFin p) * v0_u (eFin q))
    have hMp_symm : Mpᵀ = Mp := by
      ext p q; simp only [Mp, Matrix.transpose_apply, Matrix.of_apply]
      have hTpq : T_mps Am (eFin q) (eFin p) = T_mps Am (eFin p) (eFin q) := by
        have := congrFun (congrFun hT_symm (eFin p)) (eFin q); simpa using this
      by_cases h : p = q
      · subst h; simp
      · simp only [h, Ne.symm h, ↓reduceIte, hTpq]; ring
    have hMm_symm : Mmᵀ = Mm := by
      ext p q; simp only [Mm, Matrix.transpose_apply, Matrix.of_apply]
      have hTpq : T_mps Am (eFin q) (eFin p) = T_mps Am (eFin p) (eFin q) := by
        have := congrFun (congrFun hT_symm (eFin p)) (eFin q); simpa using this
      by_cases h : p = q
      · subst h; simp
      · simp only [h, Ne.symm h, ↓reduceIte, hTpq]; ring
    have hdenTot_pos : (0 : ℤ) < c.q_den * c.μ0_den * N0 := by positivity
    have hMp_psd : 0 ≤ dotProduct xf (Mp.mulVec xf) := by
      refine psd_of_checkCholFn hcholP Mp hMp_symm
        (scale := (c.sc_plus : ℝ)) (err := 1) (by exact_mod_cast hscp_pos) (by norm_num) ?_ (by simp) xf
      intro p q
      have hfeq : (c.sc_plus : ℝ) * Mp p q =
          (((c.sc_plus * ((if p.1 == q.1 then c.q_num * c.μ0_den * N0 else 0) +
            (-(get2 (c.A.getD 0 #[]) (p.1 / χ) (q.1 / χ) * get2 (c.A.getD 0 #[]) (p.1 % χ) (q.1 % χ) +
               get2 (c.A.getD 1 #[]) (p.1 / χ) (q.1 / χ) * get2 (c.A.getD 1 #[]) (p.1 % χ) (q.1 % χ) +
               get2 (c.A.getD 2 #[]) (p.1 / χ) (q.1 / χ) * get2 (c.A.getD 2 #[]) (p.1 % χ) (q.1 % χ)) *
              c.q_den * c.μ0_den * N0) +
            c.μ0_num * c.q_den * get2 c.v0 (p.1 / χ) (p.1 % χ) * get2 c.v0 (q.1 / χ) (q.1 % χ)) : ℤ) : ℝ) /
            ((c.q_den * c.μ0_den * N0 : ℤ) : ℝ)) := by
        simp only [Mp, Matrix.of_apply, hT_entry, hv_entry, q_r, μ0_r]
        by_cases h : p = q
        · subst h; simp only [beq_self_eq_true, ↓reduceIte]
          push_cast; field_simp [hqd_r.ne', hμd_r.ne', hN0_r.ne', hsN_pos.ne']
          rw [hsN2]; ring
        · have hne : p.1 ≠ q.1 := fun heq => h (Fin.ext heq)
          have hbf : (p.1 == q.1) = false := beq_false_of_ne hne
          simp only [h, hbf, Bool.false_eq_true, ↓reduceIte]
          push_cast; field_simp [hqd_r.ne', hμd_r.ne', hN0_r.ne', hsN_pos.ne']
          rw [hsN2]; ring
      rw [hfeq]
      exact abs_sub_roundDiv_le_one hdenTot_pos
    have hMm_psd : 0 ≤ dotProduct xf (Mm.mulVec xf) := by
      refine psd_of_checkCholFn hcholM Mm hMm_symm
        (scale := (c.sc_minus : ℝ)) (err := 1) (by exact_mod_cast hscm_pos) (by norm_num) ?_ (by simp) xf
      intro p q
      have hfeq : (c.sc_minus : ℝ) * Mm p q =
          (((c.sc_minus * ((if p.1 == q.1 then c.q_num * c.μ0_den * N0 else 0) +
            ((get2 (c.A.getD 0 #[]) (p.1 / χ) (q.1 / χ) * get2 (c.A.getD 0 #[]) (p.1 % χ) (q.1 % χ) +
              get2 (c.A.getD 1 #[]) (p.1 / χ) (q.1 / χ) * get2 (c.A.getD 1 #[]) (p.1 % χ) (q.1 % χ) +
              get2 (c.A.getD 2 #[]) (p.1 / χ) (q.1 / χ) * get2 (c.A.getD 2 #[]) (p.1 % χ) (q.1 % χ)) *
              c.q_den * c.μ0_den * N0) +
            (-c.μ0_num * c.q_den * get2 c.v0 (p.1 / χ) (p.1 % χ) * get2 c.v0 (q.1 / χ) (q.1 % χ))) : ℤ) : ℝ) /
            ((c.q_den * c.μ0_den * N0 : ℤ) : ℝ)) := by
        simp only [Mm, Matrix.of_apply, hT_entry, hv_entry, q_r, μ0_r]
        by_cases h : p = q
        · subst h; simp only [beq_self_eq_true, ↓reduceIte]
          push_cast; field_simp [hqd_r.ne', hμd_r.ne', hN0_r.ne', hsN_pos.ne']
          rw [hsN2]; ring
        · have hne : p.1 ≠ q.1 := fun heq => h (Fin.ext heq)
          have hbf : (p.1 == q.1) = false := beq_false_of_ne hne
          simp only [h, hbf, Bool.false_eq_true, ↓reduceIte]
          push_cast; field_simp [hqd_r.ne', hμd_r.ne', hN0_r.ne', hsN_pos.ne']
          rw [hsN2]; ring
      rw [hfeq]
      exact abs_sub_roundDiv_le_one hdenTot_pos
    have hnorm_eq : dotProduct xf xf = dotProduct x x :=
      Equiv.sum_comp eFin (fun p => x p * x p)
    have hT_quad : ∑ p : Fin d, ∑ q : Fin d, xf p * T_mps Am (eFin p) (eFin q) * xf q =
        dotProduct x ((T_mps Am).mulVec x) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, xf]
      rw [← Equiv.sum_comp eFin (fun r => ∑ s, x r * (T_mps Am r s * x s))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Equiv.sum_comp eFin (fun s => x (eFin p) * (T_mps Am (eFin p) s * x s))]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hv_quad : ∑ p : Fin d, ∑ q : Fin d, xf p * (v0_u (eFin p) * v0_u (eFin q)) * xf q =
        (dotProduct v0_u x) ^ 2 := by
      have h1 : dotProduct v0_u x = ∑ p : Fin d, v0_u (eFin p) * xf p :=
        (Equiv.sum_comp eFin (fun r => v0_u r * x r)).symm
      rw [h1, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hMp_exp : dotProduct xf (Mp.mulVec xf) =
        q_r * dotProduct x x - dotProduct x ((T_mps Am).mulVec x) + μ0_r * (dotProduct v0_u x) ^ 2 := by
      rw [← hnorm_eq, ← hT_quad, ← hv_quad]
      simp only [dotProduct, Matrix.mulVec, Mp, Matrix.of_apply]
      conv_lhs => simp only [Finset.mul_sum]
      have hdiag : ∑ p : Fin d, ∑ q : Fin d, xf p * ((if p = q then q_r else 0) * xf q) =
          q_r * ∑ p : Fin d, xf p * xf p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]
        · simp; ring
        · intro q _ hqp; simp [hqp.symm]
        · intro hm; exact absurd (Finset.mem_univ p) hm
      have hrew : ∑ p : Fin d, ∑ q : Fin d,
          xf p * (((if p = q then q_r else 0) - T_mps Am (eFin p) (eFin q) +
            μ0_r * (v0_u (eFin p) * v0_u (eFin q))) * xf q) =
          (∑ p : Fin d, ∑ q : Fin d, xf p * ((if p = q then q_r else 0) * xf q)) -
          (∑ p : Fin d, ∑ q : Fin d, xf p * T_mps Am (eFin p) (eFin q) * xf q) +
          μ0_r * (∑ p : Fin d, ∑ q : Fin d, xf p * (v0_u (eFin p) * v0_u (eFin q)) * xf q) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hrew, hdiag]
    have hMm_exp : dotProduct xf (Mm.mulVec xf) =
        q_r * dotProduct x x + dotProduct x ((T_mps Am).mulVec x) - μ0_r * (dotProduct v0_u x) ^ 2 := by
      rw [← hnorm_eq, ← hT_quad, ← hv_quad]
      simp only [dotProduct, Matrix.mulVec, Mm, Matrix.of_apply]
      conv_lhs => simp only [Finset.mul_sum]
      have hdiag : ∑ p : Fin d, ∑ q : Fin d, xf p * ((if p = q then q_r else 0) * xf q) =
          q_r * ∑ p : Fin d, xf p * xf p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]
        · simp; ring
        · intro q _ hqp; simp [hqp.symm]
        · intro hm; exact absurd (Finset.mem_univ p) hm
      have hrew : ∑ p : Fin d, ∑ q : Fin d,
          xf p * (((if p = q then q_r else 0) + T_mps Am (eFin p) (eFin q) -
            μ0_r * (v0_u (eFin p) * v0_u (eFin q))) * xf q) =
          (∑ p : Fin d, ∑ q : Fin d, xf p * ((if p = q then q_r else 0) * xf q)) +
          (∑ p : Fin d, ∑ q : Fin d, xf p * T_mps Am (eFin p) (eFin q) * xf q) -
          μ0_r * (∑ p : Fin d, ∑ q : Fin d, xf p * (v0_u (eFin p) * v0_u (eFin q)) * xf q) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hrew, hdiag]
    rw [abs_le]; constructor <;> linarith
  -- 6. Apply `Spin1MPS.symm_spectral_envelope_even` with `r_neg = 0`!
  have hq_pos_r : 0 < q_r := div_pos (by exact_mod_cast hqn_pos) hqd_r
  have hμ_gt_q : q_r < μ0_r := by
    dsimp [q_r, μ0_r]; rw [div_lt_div_iff₀ hqd_r hμd_r]; exact_mod_cast hq_lt_μ
  have hε_lt_r : ε0_r < μ0_r - q_r := by
    dsimp [ε0_r, μ0_r, q_r]
    rw [div_sub_div _ _ hμd_r.ne' hqd_r.ne', div_lt_div_iff₀ hεd_r (mul_pos hμd_r hqd_r)]
    have hcast : (c.ε0_num : ℝ) * (c.μ0_den : ℝ) * (c.q_den : ℝ) <
        ((c.μ0_num : ℝ) * (c.q_den : ℝ) - (c.q_num : ℝ) * (c.μ0_den : ℝ)) * (c.ε0_den : ℝ) := by
      exact_mod_cast hε_lt_gap
    linarith
  have hpert_r : 2 * (ε0_r / (μ0_r - q_r)) * nBv_r + (ε0_r / (μ0_r - q_r)) ^ 2 * (CB_r + b0_r) ≤ b0_r - b0e_r := by
    have hq_cast : ((2 * (((c.ε0_num : ℚ) / (c.ε0_den : ℚ)) /
        (((c.μ0_num : ℚ) / (c.μ0_den : ℚ)) - ((c.q_num : ℚ) / (c.q_den : ℚ)))) *
        ((c.normBv0_num : ℚ) / (c.normBv0_den : ℚ)) +
        (((c.ε0_num : ℚ) / (c.ε0_den : ℚ)) /
        (((c.μ0_num : ℚ) / (c.μ0_den : ℚ)) - ((c.q_num : ℚ) / (c.q_den : ℚ)))) ^ 2 *
        (((c.CB_num : ℚ) / (c.CB_den : ℚ)) + ((c.b0_num : ℚ) / (c.b0_den : ℚ))) : ℚ) : ℝ) ≤
        ((((c.b0_num : ℚ) / (c.b0_den : ℚ)) - ((c.b0eff_num : ℚ) / (c.b0eff_den : ℚ)) : ℚ) : ℝ) := by
      exact_mod_cast hpert
    simpa [q_r, μ0_r, ε0_r, b0_r, b0e_r, nBv_r, CB_r] using hq_cast
  have hF2_le_r : Matrix.trace (T_mps Am * T_mps Am) - μ0_r ^ 2 -
      ((0 : ℕ) : ℝ) * (-(-q_r - 1) - 0) ^ 2 ≤ F2_r := by
    rw [← traceT2Int_cast_real χ c.A]
    have hq_cast : ((((traceT2Int χ c.A : ℚ) - ((c.μ0_num : ℚ) / (c.μ0_den : ℚ)) ^ 2) : ℚ) : ℝ) ≤
        (((c.F2_num : ℚ) / (c.F2_den : ℚ) : ℚ) : ℝ) := by exact_mod_cast hF2_chk
    simpa [μ0_r, F2_r] using hq_cast
  have henv_r : CB_r * F2_r * q_r ^ (c.L₀ - 4) ≤ b0e_r * μ0_r ^ (c.L₀ - 2) := by
    have hq_cast : (((((c.CB_num : ℚ) / (c.CB_den : ℚ)) * ((c.F2_num : ℚ) / (c.F2_den : ℚ)) *
        ((c.q_num : ℚ) / (c.q_den : ℚ)) ^ (c.L₀ - 4)) : ℚ) : ℝ) ≤
        ((((c.b0eff_num : ℚ) / (c.b0eff_den : ℚ)) *
        ((c.μ0_num : ℚ) / (c.μ0_den : ℚ)) ^ (c.L₀ - 2) : ℚ) : ℝ) := by exact_mod_cast henv_chk
    simpa [CB_r, F2_r, q_r, b0e_r, μ0_r] using hq_cast
  have hε0_nn_r : 0 ≤ ε0_r := div_nonneg (by exact_mod_cast hεn_nn) hεd_r.le
  have hnBv_nn_r : 0 ≤ nBv_r := div_nonneg (by exact_mod_cast hnBvn_nn) hnBvd_r.le
  have hb0_pos_r : 0 < b0_r := div_pos (by exact_mod_cast hb0n_pos) hb0d_r
  have hb0e_pos_r : 0 < b0e_r := div_pos (by exact_mod_cast hb0en_pos) hb0ed_r
  have hF2_nn_r : 0 ≤ F2_r := div_nonneg (by exact_mod_cast hF2n_nn) hF2d_r.le
  intro L hL_even hL_ge
  have ⟨hnorm, henergy⟩ := symm_spectral_envelope_even (r_neg := 0) hT_herm (B_shifted_symm Am D_r a_r)
    hCB_nn hCB_op hq_pos_r hμ_gt_q (by linarith : -q_r - 1 < -q_r)
    v0_u hv0_unit Fin.elim0 (fun m => Fin.elim0 m) (fun m => Fin.elim0 m)
    hS_def hv0_ray_ge hε0_nn_r hε_lt_r hr0
    hB_symm hBv0_norm hnBv_nn_r
    hB_v0 hb0_pos_r hb0e_pos_r
    hpert_r (le_refl 0) (by linarith) (by simp) (le_refl 0)
    (fun _ => by simp) (Or.inl rfl) hL0_4 hF2_nn_r
    hF2_le_r henv_r hL_even hL_ge
  rw [trace_B_shifted_symm_eq] at henergy
  exact exists_real_cart_rayleigh_of_mps_trace (by omega) Am D_r a_r hnorm henergy

end HaldaneMacroBand.MPSCheckers
