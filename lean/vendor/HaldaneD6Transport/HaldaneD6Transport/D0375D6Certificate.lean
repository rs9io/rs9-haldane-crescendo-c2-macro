import HaldaneD6Transport.Spin1D6Transfer
import HaldaneD6Transport.SharpenedTransport
import HaldaneD6Transport.CandidateAIntervals
import Mathlib.Tactic

/-!
# Positive-Anisotropy `D = +3/8` Degree-16 `D_6` Certificate & Sharpened Intervals (`RS9-1431` + `RS9-1419`)

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
Date: 1 December 2026

Auto-generated directly from frozen `rs9-haldane-d0375-sdp/data/n16_breakthrough_and_dual_certs.json`
(zero manual transcription). Wires our pure-kernel `D_6` 5-sector compactness theorem
`spin1_D6_sector_moments` (`HaldaneD6Transport.Spin1D6Transfer`) and sharpened transport engine
(`HaldaneD6Transport.SharpenedTransport`) directly to the concrete `3^L × 3^L` physical spin-1
Hamiltonian `H_spin1` at `D = +3/8` (`a = 1169211 / 10^6`):

1. **Pure-Kernel Degree-16 Filter Engine (`checkRay16`, `polynomial_filter16_ray_tsum`)** and
   **Generic `D_6` 5-Sector Degree-16 Center Extractor (`d6_deg16_center_seed_and_tail`)** in
   canonical `[0: A1, 1: A2, 2: B, 3: E1, 4: E2]` order with exact `L1` error bounds
   `(1, 1, 1/2, 2/3, 2/3)`.
2. **Full `ε = 10⁻⁵` Certificate (`D0375_n16_D6_chi48_eps1e5`, `b = (20, 30)`, cubic `3/2` transfer,
   `L_trial = 192`, 130 raw `n = 4..16` `D_6` trace boxes):**
   - Center `D = 3/8`: even `L ≥ 3072`, `γ_L > Real.log 20 / 960` (`d0375_eps1e5_physical_gap_3072` & `charpoly`);
   - Sharpened 5-round interval `|D - 3/8| ≤ 2 × 10⁻⁶`: even `L ≥ 3072`, `γ_L > Real.log 20 / 960`;
   - Sharpened 6-round interval `|D - 3/8| ≤ 4 × 10⁻⁶`: even `L ≥ 6144`, `γ_L > Real.log 20 / 1920`.
3. **High-Precision `ε = 10⁻⁶` Certificate (`D0375_n16_D6_chi48_eps1e6`, `b = (20, 27)`, `27/20` transfer,
   `L_trial = 160`, 130 raw `n = 4..16` `D_6` trace boxes):**
   - Center `D = 3/8`: even `L ≥ 1280`, `γ_L > Real.log 20 / 432` (`d0375_eps1e6_physical_gap_1280` & `charpoly`);
   - Sharpened 4-round interval `|D - 3/8| ≤ 3 × 10⁻⁶`: even `L ≥ 1280`, `γ_L > Real.log 20 / 432`;
   - Sharpened 5-round interval `|D - 3/8| ≤ 8 × 10⁻⁶`: even `L ≥ 2560`, `γ_L > Real.log 20 / 864`.

*Explicit trust boundary:* These physical gap theorems are conditional on the 130 outward physical
`D_6` trace enclosures for `n = 4..16` and the single variational trial vector (`L = 192` / `L = 160`);
all transfer-operator compactness, `D_6` sector inversion, degree-16 ray exclusion, capped-mass
extraction, `p/q` temperature transfer, sharpened interval transport, and coupled bootstrap steps are
verified unconditionally inside Lean 4's pure kernel (`[propext, Classical.choice, Quot.sound]`).
-/

namespace HaldaneD6Transport.D0375D6Certificate

open scoped BigOperators Matrix
open Matrix PurityBootstrap PurityBootstrap.ExactCertificates PurityBootstrap.MomentInit
open PurityBootstrap.Spin1Hamiltonian PurityBootstrap.Spin1PhysicalGap PurityBootstrap.LieTrotter
open PurityBootstrap.Spin1Interval
open HaldaneD6Transport.MatrixCalculus HaldaneD6Transport.Spin1D6Transfer
open HaldaneD6Transport.SharpenedTransport
open HaldaneD6Transport.CandidateAIntervals
  (spin1_ascEigs_ground_le_zero_of_rayleigh matZ_ge_one_of_ascEigs_le Z_spin1_congr_n rel_tail_congr_n)

/-! ## Section 1: Pure-Kernel Degree-16 `D_6` Filter & Dominance Engine -/

/-- Exact energy shift `a = 1169211 / 1000000` for `D = +3/8` (`chi = 48` Arb witness). -/
noncomputable def d0375Shift : ℝ := (1169211 : ℝ) / 1000000

/-- Extract the 5 scaled (`10⁻⁹`) rational raw seam trace centers `(I, Z, X, R1, R2)` at degree `n ∈ [4..16]`. -/
def d6Raw5 (tbl : List (ℤ × ℤ × ℤ × ℤ × ℤ)) (n : ℕ) : ℚ × ℚ × ℚ × ℚ × ℚ :=
  if 4 ≤ n then
    let r := tbl.getD (n - 4) (0, 0, 0, 0, 0)
    ((r.1 : ℚ) / 1000000000, (r.2.1 : ℚ) / 1000000000, (r.2.2.1 : ℚ) / 1000000000,
     (r.2.2.2.1 : ℚ) / 1000000000, (r.2.2.2.2 : ℚ) / 1000000000)
  else (0, 0, 0, 0, 0)

/-- Projected `D_6` sector moment center `s : Fin 5` (`[A1, A2, B, E1, E2]`) at degree `n`. -/
def d6Moment (tbl : List (ℤ × ℤ × ℤ × ℤ × ℤ)) (sec : Fin 5) (n : ℕ) : ℚ :=
  let r := d6Raw5 tbl n
  d6SectorProj r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 sec

/-- Exact `D_6` sector error bound `d6SectorEpsFactor sec * eps`. -/
def d6SectorEps (eps : ℚ) (sec : Fin 5) : ℚ :=
  d6SectorEpsFactor sec * eps

/-- Upper bound on the degree-16 sector mass `∑_i |λ_{s,i}|^16`. -/
def d6Mass (tbl : List (ℤ × ℤ × ℤ × ℤ × ℤ)) (eps : ℚ) (sec : Fin 5) : ℚ :=
  d6Moment tbl sec 16 + d6SectorEps eps sec

/-- Degree-16 nonnegative polynomial `x^4 * (∑_{i=0}^6 q_i x^i)^2` as a length-17 integer list. -/
def filterPoly16 (q : List ℤ) : List ℤ :=
  (List.range 17).map fun d =>
    (List.range q.length).foldl (fun acc i =>
      (List.range q.length).foldl (fun acc2 j =>
        if i + j + 4 = d then acc2 + q.getD i 0 * q.getD j 0 else acc2) acc) 0

/-- Moment upper bound `B = ∑_{d=4}^{16} (f_d c_d + |f_d| ε_s)` for a degree-16 filter on sector `sec`. -/
def filter16Upper (tbl : List (ℤ × ℤ × ℤ × ℤ × ℤ)) (eps : ℚ) (sec : Fin 5) (coeffs : List ℤ) : ℚ :=
  ((List.range 17).map fun d =>
    let c : ℤ := coeffs.getD d 0
    (c : ℚ) * d6Moment tbl sec d + (|c| : ℚ) * d6SectorEps eps sec).sum

/-- Integer-cleared Taylor coefficient of `q_den^16 * F(sign * (p / q_den + y))` at `(q_den * y)^j`. -/
def shiftedFilter16Int (coeffs : List ℤ) (sign p q_den : ℤ) (j : ℕ) : ℤ :=
  ((List.range 17).map fun d =>
    if j ≤ d then
      coeffs.getD d 0 * (sign ^ d) * (Nat.choose d j : ℤ) * (p ^ (d - j)) * (q_den ^ (16 - d))
    else 0).sum

/-- Pure-integer one-sided degree-16 ray checker (`decide +kernel`). -/
def checkRay16 (tbl : List (ℤ × ℤ × ℤ × ℤ × ℤ)) (eps : ℚ) (sec : Fin 5) (ray : ℤ × ℚ × List ℤ) : Bool :=
  let (sign, cap, q) := ray
  let coeffs := filterPoly16 q
  let B := filter16Upper tbl eps sec coeffs
  let p : ℤ := cap.num
  let qd : ℤ := (cap.den : ℤ)
  let c0 : ℤ := shiftedFilter16Int coeffs sign p qd 0
  decide (0 < cap) &&
  decide (sign = 1 ∨ sign = -1) &&
  decide (q.length ≤ 7) &&
  decide (B.num * qd ^ 16 < c0 * (B.den : ℤ)) &&
  (List.range 16).all (fun j => decide (0 ≤ shiftedFilter16Int coeffs sign p qd (j + 1)))

/-- Check all 10 signed rays `(0,+),(0,-),(1,+),(1,-),(2,+),(2,-),(3,+),(3,-),(4,+),(4,-)` for one `D_6` table. -/
def checkAll10Rays16 (tbl : List (ℤ × ℤ × ℤ × ℤ × ℤ)) (eps : ℚ) (rays : List (ℤ × ℚ × List ℤ)) : Bool :=
  decide ((rays.getD 0 (1, 1, [])).1 = 1) && checkRay16 tbl eps 0 (rays.getD 0 (1, 1, [])) &&
  decide ((rays.getD 1 (-1, 1, [])).1 = -1) && checkRay16 tbl eps 0 (rays.getD 1 (-1, 1, [])) &&
  decide ((rays.getD 2 (1, 1, [])).1 = 1) && checkRay16 tbl eps 1 (rays.getD 2 (1, 1, [])) &&
  decide ((rays.getD 3 (-1, 1, [])).1 = -1) && checkRay16 tbl eps 1 (rays.getD 3 (-1, 1, [])) &&
  decide ((rays.getD 4 (1, 1, [])).1 = 1) && checkRay16 tbl eps 2 (rays.getD 4 (1, 1, [])) &&
  decide ((rays.getD 5 (-1, 1, [])).1 = -1) && checkRay16 tbl eps 2 (rays.getD 5 (-1, 1, [])) &&
  decide ((rays.getD 6 (1, 1, [])).1 = 1) && checkRay16 tbl eps 3 (rays.getD 6 (1, 1, [])) &&
  decide ((rays.getD 7 (-1, 1, [])).1 = -1) && checkRay16 tbl eps 3 (rays.getD 7 (-1, 1, [])) &&
  decide ((rays.getD 8 (1, 1, [])).1 = 1) && checkRay16 tbl eps 4 (rays.getD 8 (1, 1, [])) &&
  decide ((rays.getD 9 (-1, 1, [])).1 = -1) && checkRay16 tbl eps 4 (rays.getD 9 (-1, 1, []))

/-- Check all 16th-power intermediate enclosures (enforcing strict positivity `0 < lo16_lo` and `0 < c_s`). -/
def checkD6Pows16 (lo lo16_lo lo16_hi : ℚ) (rays : List (ℤ × ℚ × List ℤ))
    (c0 c1 c2 c3 c4 : ℚ) : Bool :=
  decide (0 < lo) && decide (0 < lo16_lo) && decide (lo16_lo ≤ lo ^ 16) && decide (lo ^ 16 ≤ lo16_hi) &&
  decide (0 < c0) && decide ((max (rays.getD 0 (1, 1, [])).2.1 (rays.getD 1 (-1, 1, [])).2.1) ^ 16 ≤ c0) &&
  decide (0 < c1) && decide ((max (rays.getD 2 (1, 1, [])).2.1 (rays.getD 3 (-1, 1, [])).2.1) ^ 16 ≤ c1) &&
  decide (0 < c2) && decide ((max (rays.getD 4 (1, 1, [])).2.1 (rays.getD 5 (-1, 1, [])).2.1) ^ 16 ≤ c2) &&
  decide (0 < c3) && decide ((max (rays.getD 6 (1, 1, [])).2.1 (rays.getD 7 (-1, 1, [])).2.1) ^ 16 ≤ c3) &&
  decide (0 < c4) && decide ((max (rays.getD 8 (1, 1, [])).2.1 (rays.getD 9 (-1, 1, [])).2.1) ^ 16 ≤ c4)

/-- Check all dominance, `U_trial_ceil`, `p_tr / q_tr` power transfer, and Round-0 `(P0, Q0)` inequalities. -/
def checkD6Initial16 (tbl1 tbl2 : List (ℤ × ℤ × ℤ × ℤ × ℤ)) (eps : ℚ)
    (r_s p_tr q_tr : ℕ)
    (lo1_lo lo1_hi c1_0 c1_1 c1_2 c1_3 c1_4 U_ceil : ℚ)
    (lo2_lo lo2_hi c2_1 c2_2 c2_3 c2_4 rel_tail P0 Q0 : ℚ) : Bool :=
  let r_t := 2 * r_s
  let m1_0 := d6Mass tbl1 eps 0
  let m1_1 := d6Mass tbl1 eps 1
  let m1_2 := d6Mass tbl1 eps 2
  let m1_3 := d6Mass tbl1 eps 3
  let m1_4 := d6Mass tbl1 eps 4
  let o1_rt := cappedMassQ m1_1 c1_1 r_t + 2 * cappedMassQ m1_2 c1_2 r_t +
               2 * cappedMassQ m1_3 c1_3 r_t + 2 * cappedMassQ m1_4 c1_4 r_t
  let tail1_nt := (m1_0 - lo1_lo) ^ r_t + o1_rt
  let m2_0 := d6Mass tbl2 eps 0
  let m2_1 := d6Mass tbl2 eps 1
  let m2_2 := d6Mass tbl2 eps 2
  let m2_3 := d6Mass tbl2 eps 3
  let m2_4 := d6Mass tbl2 eps 4
  let o2_rs := cappedMassQ m2_1 c2_1 r_s + 2 * cappedMassQ m2_2 c2_2 r_s +
               2 * cappedMassQ m2_3 c2_3 r_s + 2 * cappedMassQ m2_4 c2_4 r_s
  let o2_rt := cappedMassQ m2_1 c2_1 r_t + 2 * cappedMassQ m2_2 c2_2 r_t +
               2 * cappedMassQ m2_3 c2_3 r_t + 2 * cappedMassQ m2_4 c2_4 r_t
  let tail2_ns := (m2_0 - lo2_lo) ^ r_s + o2_rs
  decide (cappedMassQ m1_0 lo1_hi r_t + o1_rt < 1) &&
  decide (lo1_lo ≤ m1_0) &&
  decide (cappedMassQ m2_0 lo2_hi r_t + o2_rt < 1) &&
  decide (lo2_lo ≤ m2_0) &&
  decide (c1_0 ^ r_t + tail1_nt ≤ U_ceil) &&
  decide ((1 : ℚ) < U_ceil) &&
  decide (0 ≤ rel_tail) &&
  decide ((U_ceil - 1) ^ p_tr ≤ rel_tail ^ q_tr) &&
  decide (1 - (1 + tail2_ns / lo2_lo ^ r_s)⁻¹ ^ 2 ≤ P0) &&
  decide (1 - (1 + rel_tail)⁻¹ ^ 2 ≤ Q0) &&
  decide (0 ≤ tail2_ns) &&
  decide (0 ≤ m1_1) && decide (0 ≤ m1_2) && decide (0 ≤ m1_3) && decide (0 ≤ m1_4) &&
  decide (0 ≤ m2_1) && decide (0 ≤ m2_2) && decide (0 ≤ m2_3) && decide (0 ≤ m2_4)

/-! ### Soundness Proofs for Degree-16 Filters & `D_6` Dominant-Eigenvalue Extraction -/

lemma filterPoly16_eval_eq (q : List ℤ) (hq : q.length ≤ 7) (x : ℝ) :
    ∑ d : Fin 17, ((filterPoly16 q).getD d.val 0 : ℝ) * x ^ d.val =
      x ^ 4 * (∑ i ∈ Finset.range q.length, (q.getD i 0 : ℝ) * x ^ i) ^ 2 := by
  have hget : ∀ d : Fin 17, ((filterPoly16 q).getD d.val 0 : ℝ) =
      ∑ i ∈ Finset.range q.length, ∑ j ∈ Finset.range q.length,
        if i + j + 4 = d.val then (q.getD i 0 : ℝ) * (q.getD j 0 : ℝ) else 0 := by
    intro d
    unfold filterPoly16
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range d.isLt,
      Option.map_some, Option.getD_some]
    have hfold : ∀ (n : ℕ) (g : ℕ → ℤ) (init : ℤ),
        (List.range n).foldl (fun acc k => acc + g k) init = init + ∑ k ∈ Finset.range n, g k := by
      intro n g; induction n with
      | zero => intro init; simp
      | succ n ih =>
        intro init
        rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; simp [add_assoc]
    have hinner : ∀ (i : ℕ) (init : ℤ),
        (List.range q.length).foldl
          (fun acc2 j => if i + j + 4 = d.val then acc2 + q.getD i 0 * q.getD j 0 else acc2) init =
        init + ∑ j ∈ Finset.range q.length,
          if i + j + 4 = d.val then q.getD i 0 * q.getD j 0 else 0 := fun i init => by
      have heq : (fun acc2 j => if i + j + 4 = d.val then acc2 + q.getD i 0 * q.getD j 0 else acc2) =
          (fun acc2 j => acc2 + if i + j + 4 = d.val then q.getD i 0 * q.getD j 0 else 0) := by
        funext acc2 j; split_ifs <;> ring
      rw [heq, hfold]
    have houter :
        (List.range q.length).foldl (fun acc i =>
          (List.range q.length).foldl
            (fun acc2 j => if i + j + 4 = d.val then acc2 + q.getD i 0 * q.getD j 0 else acc2) acc) 0 =
        ∑ i ∈ Finset.range q.length, ∑ j ∈ Finset.range q.length,
          if i + j + 4 = d.val then q.getD i 0 * q.getD j 0 else 0 := by
      have heq : (fun acc i =>
          (List.range q.length).foldl
            (fun acc2 j => if i + j + 4 = d.val then acc2 + q.getD i 0 * q.getD j 0 else acc2) acc) =
          (fun acc i => acc + ∑ j ∈ Finset.range q.length,
            if i + j + 4 = d.val then q.getD i 0 * q.getD j 0 else 0) := by
        funext acc i; exact hinner i acc
      rw [heq, hfold, zero_add]
    rw [houter]; push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp_rw [hget, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' : i < q.length := Finset.mem_range.mp hi
  have hj' : j < q.length := Finset.mem_range.mp hj
  let d0 : Fin 17 := ⟨i + j + 4, by omega⟩
  rw [Finset.sum_eq_single d0]
  · simp [d0]; rw [pow_add, pow_add]; ring
  · intro d _ hne
    have hval : i + j + 4 ≠ d.val := fun h => hne (Fin.ext h.symm)
    simp [hval]
  · intro h; exact absurd (Finset.mem_univ d0) h

lemma filterPoly16_zero_low (q : List ℤ) (d : Fin 17) (hd : d.val < 4) :
    (filterPoly16 q).getD d.val 0 = 0 := by
  unfold filterPoly16
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range d.isLt,
    Option.map_some, Option.getD_some]
  have hfold0 : ∀ (l : List ℕ) (f : ℤ → ℕ → ℤ), (∀ x ∈ l, f 0 x = 0) → l.foldl f 0 = 0 := by
    intro l; induction l with
    | nil => intros; rfl
    | cons x xs ih =>
      intro f hf; simp only [List.foldl_cons, hf x (by simp)]
      exact ih f fun y hy => hf y (by simp [hy])
  refine hfold0 _ _ fun i _ => hfold0 _ _ fun j _ => ?_
  have hne : ¬ (i + j + 4 = d.val) := by omega
  simp [hne]

lemma shiftedFilter16Int_eval_eq (coeffs : List ℤ) (sign : ℤ) (cap : ℚ) (y : ℝ) :
    ((cap.den : ℝ) ^ 16) *
      ∑ d : Fin 17, (coeffs.getD d.val 0 : ℝ) * ((sign : ℝ) * ((cap : ℝ) + y)) ^ d.val =
    ∑ j : Fin 17, (shiftedFilter16Int coeffs sign cap.num (cap.den : ℤ) j.val : ℝ) *
      ((cap.den : ℝ) * y) ^ j.val := by
  have hlist : ∀ (n : ℕ) (g : ℕ → ℤ),
      (((List.range n).map g).sum : ℝ) = ∑ d ∈ Finset.range n, (g d : ℝ) := fun n g => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Int.cast_add, ih, Finset.sum_range_succ]
  have hq_ne : (cap.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr cap.den_nz
  have hcap_eq : (cap.den : ℝ) * ((cap : ℝ) + y) = (cap.num : ℝ) + (cap.den : ℝ) * y := by
    rw [mul_add, Rat.cast_def]; field_simp [hq_ne]
  have hS : ∀ j : Fin 17,
      (shiftedFilter16Int coeffs sign cap.num (cap.den : ℤ) j.val : ℝ) =
      ∑ d : Fin 17,
        if j.val ≤ d.val then
          (coeffs.getD d.val 0 : ℝ) * ((sign : ℝ) ^ d.val) * (Nat.choose d.val j.val : ℝ) *
          ((cap.num : ℝ) ^ (d.val - j.val)) * ((cap.den : ℝ) ^ (16 - d.val))
        else 0 := fun j => by
    unfold shiftedFilter16Int
    rw [hlist, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> push_cast <;> rfl
  simp_rw [hS, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hpow16 : (cap.den : ℝ) ^ 16 = (cap.den : ℝ) ^ (16 - d.val) * (cap.den : ℝ) ^ d.val := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : d.val ≤ 16)]
  have hLHS :
      (cap.den : ℝ) ^ 16 * ((coeffs.getD d.val 0 : ℝ) * ((sign : ℝ) * ((cap : ℝ) + y)) ^ d.val) =
      (coeffs.getD d.val 0 : ℝ) * ((sign : ℝ) ^ d.val) * ((cap.den : ℝ) ^ (16 - d.val)) *
      ((cap.num : ℝ) + (cap.den : ℝ) * y) ^ d.val := by
    rw [hpow16, mul_pow, ← hcap_eq, mul_pow]; ring
  rw [hLHS, add_comm (cap.num : ℝ), add_pow, Finset.mul_sum]
  have hrange : ∑ j : Fin 17,
      (if j.val ≤ d.val then
        (coeffs.getD d.val 0 : ℝ) * ((sign : ℝ) ^ d.val) * (Nat.choose d.val j.val : ℝ) *
        ((cap.num : ℝ) ^ (d.val - j.val)) * ((cap.den : ℝ) ^ (16 - d.val))
      else 0) * ((cap.den : ℝ) * y) ^ j.val =
      ∑ j ∈ Finset.range (d.val + 1),
        (coeffs.getD d.val 0 : ℝ) * (sign : ℝ) ^ d.val * (cap.den : ℝ) ^ (16 - d.val) *
        (((cap.den : ℝ) * y) ^ j * (cap.num : ℝ) ^ (d.val - j) * (Nat.choose d.val j : ℝ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      (if j ≤ d.val then
        (coeffs.getD d.val 0 : ℝ) * ((sign : ℝ) ^ d.val) * (Nat.choose d.val j : ℝ) *
        ((cap.num : ℝ) ^ (d.val - j)) * ((cap.den : ℝ) ^ (16 - d.val))
      else 0) * ((cap.den : ℝ) * y) ^ j)]
    have hsub : Finset.range (d.val + 1) ⊆ Finset.range 17 := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ d.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [hjle, ↓reduceIte]; ring
    · intro j _ hnot
      have hjgt : ¬ (j ≤ d.val) := fun hle => hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [hjgt]
  exact hrange.symm

/-- **Soundness of `checkRay16`**: if `checkRay16 tbl eps sec ray = true` and `lam`'s moments match
`d6Moment tbl sec n` within `d6SectorEps eps sec` for `n = 4..16`, then `sign * lam i < cap` for all `i`. -/
theorem polynomial_filter16_ray_tsum {ι : Type*} (lam : ι → ℝ)
    (tbl : List (ℤ × ℤ × ℤ × ℤ × ℤ)) (eps : ℚ) (sec : Fin 5) (ray : ℤ × ℚ × List ℤ)
    (hcheck : checkRay16 tbl eps sec ray = true)
    (hsumm : ∀ n : ℕ, 4 ≤ n → Summable (fun i => |lam i| ^ n))
    (hmom : ∀ n : ℕ, 4 ≤ n → n ≤ 16 →
      |(∑' i, lam i ^ n) - (d6Moment tbl sec n : ℝ)| ≤ (d6SectorEps eps sec : ℝ)) :
    ∀ i : ι, (ray.1 : ℝ) * lam i < (ray.2.1 : ℝ) := by
  rcases ray with ⟨sign, cap, q⟩
  dsimp [checkRay16] at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨hcap_pos, hsign_pm⟩, hq_len⟩, hB_lt⟩, hall⟩
  set coeffs := filterPoly16 q
  set B := filter16Upper tbl eps sec coeffs
  have hB_eq : (B : ℝ) =
      (∑ d : Fin 17, (coeffs.getD d.val 0 : ℝ) * (d6Moment tbl sec d.val : ℝ)) +
      (d6SectorEps eps sec : ℝ) * (∑ d : Fin 17, |(coeffs.getD d.val 0 : ℝ)|) := by
    dsimp [B, filter16Upper]
    have hlist : ∀ (n : ℕ) (g : ℕ → ℚ),
        (((List.range n).map g).sum : ℝ) = ∑ d ∈ Finset.range n, (g d : ℝ) := fun n g => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          Rat.cast_add, ih, Finset.sum_range_succ]
    rw [hlist, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast; ring
  have hF_nn : ∀ x : ℝ, 0 ≤ ∑ d : Fin 17, (coeffs.getD d.val 0 : ℝ) * x ^ d.val := fun x => by
    rw [filterPoly16_eval_eq q hq_len x]; positivity
  have hF_gt : ∀ x : ℝ, (cap : ℝ) ≤ (sign : ℝ) * x →
      (B : ℝ) < ∑ d : Fin 17, (coeffs.getD d.val 0 : ℝ) * x ^ d.val := fun x hx => by
    set y : ℝ := (sign : ℝ) * x - (cap : ℝ)
    have hy : 0 ≤ y := by dsimp [y]; linarith
    have hx_eq : x = (sign : ℝ) * ((cap : ℝ) + y) := by
      rcases hsign_pm with rfl | rfl <;> (dsimp [y]; push_cast; ring)
    have hq_pos : (0 : ℝ) < (cap.den : ℝ) := Nat.cast_pos.mpr cap.pos
    have hq16_pos : (0 : ℝ) < (cap.den : ℝ) ^ 16 := pow_pos hq_pos 16
    rw [hx_eq]
    suffices hmul : (cap.den : ℝ) ^ 16 * (B : ℝ) <
        (cap.den : ℝ) ^ 16 * ∑ d : Fin 17, (coeffs.getD d.val 0 : ℝ) * ((sign : ℝ) * ((cap : ℝ) + y)) ^ d.val by
      exact lt_of_mul_lt_mul_left hmul hq16_pos.le
    rw [shiftedFilter16Int_eval_eq, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one]
    have h0_lt : (cap.den : ℝ) ^ 16 * (B : ℝ) <
        (shiftedFilter16Int coeffs sign cap.num (cap.den : ℤ) 0 : ℝ) := by
      have hBden_pos : (0 : ℝ) < (B.den : ℝ) := Nat.cast_pos.mpr B.pos
      have hR : ((B.num : ℝ) * ((cap.den : ℝ) ^ 16)) <
          (shiftedFilter16Int coeffs sign cap.num (cap.den : ℤ) 0 : ℝ) * (B.den : ℝ) := by
        exact_mod_cast hB_lt
      rw [Rat.cast_def]
      have : (cap.den : ℝ) ^ 16 * ((B.num : ℝ) / (B.den : ℝ)) =
          ((B.num : ℝ) * (cap.den : ℝ) ^ 16) / (B.den : ℝ) := by ring
      rw [this, div_lt_iff₀ hBden_pos]; exact hR
    have htail_nn : 0 ≤ ∑ j : Fin 16,
        (shiftedFilter16Int coeffs sign cap.num (cap.den : ℤ) (j.val + 1) : ℝ) *
          ((cap.den : ℝ) * y) ^ (j.val + 1) := by
      refine Finset.sum_nonneg fun j _ => ?_
      have hj_ok : (0 : ℤ) ≤ shiftedFilter16Int coeffs sign cap.num (cap.den : ℤ) (j.val + 1) :=
        of_decide_eq_true (List.all_eq_true.mp hall j.val (List.mem_range.mpr j.isLt))
      exact mul_nonneg (by exact_mod_cast hj_ok) (pow_nonneg (mul_nonneg hq_pos.le hy) _)
    linarith
  have hterm_summ : ∀ d : Fin 17, Summable (fun i => (coeffs.getD d.val 0 : ℝ) * lam i ^ d.val) := fun d => by
    by_cases h0 : (coeffs.getD d.val 0 : ℝ) = 0
    · simp_rw [h0, zero_mul]; exact summable_zero
    · have hd4 : 4 ≤ d.val := by
        by_contra hlt; push Not at hlt
        apply h0; dsimp only [coeffs]; rw [filterPoly16_zero_low q d hlt]; norm_num
      have habs : Summable (fun i => |lam i ^ d.val|) := by simpa [abs_pow] using hsumm d.val hd4
      exact (Summable.of_abs habs).mul_left _
  have hF_summ : Summable (fun i => ∑ d : Fin 17, (coeffs.getD d.val 0 : ℝ) * lam i ^ d.val) :=
    summable_sum fun d _ => hterm_summ d
  have htsum_le : ∑' i, (∑ d : Fin 17, (coeffs.getD d.val 0 : ℝ) * lam i ^ d.val) ≤ (B : ℝ) := by
    rw [hB_eq, Summable.tsum_finsetSum fun d _ => hterm_summ d]
    simp_rw [tsum_mul_left]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    by_cases h0 : (coeffs.getD d.val 0 : ℝ) = 0
    · rw [h0]; simp
    · have hd4 : 4 ≤ d.val := by
        by_contra hlt; push Not at hlt
        apply h0; dsimp only [coeffs]; rw [filterPoly16_zero_low q d hlt]; norm_num
      have herr := hmom d.val hd4 (by omega)
      have h1 : (coeffs.getD d.val 0 : ℝ) * ((∑' i, lam i ^ d.val) - (d6Moment tbl sec d.val : ℝ)) ≤
          |(coeffs.getD d.val 0 : ℝ)| * (d6SectorEps eps sec : ℝ) := by
        calc _ ≤ |(coeffs.getD d.val 0 : ℝ) * ((∑' i, lam i ^ d.val) - (d6Moment tbl sec d.val : ℝ))| := le_abs_self _
          _ = |(coeffs.getD d.val 0 : ℝ)| * |(∑' i, lam i ^ d.val) - (d6Moment tbl sec d.val : ℝ)| := abs_mul _ _
          _ ≤ |(coeffs.getD d.val 0 : ℝ)| * (d6SectorEps eps sec : ℝ) := mul_le_mul_of_nonneg_left herr (abs_nonneg _)
      linarith
  intro i
  by_contra hge; push Not at hge
  have hsingle : (∑ d : Fin 17, (coeffs.getD d.val 0 : ℝ) * lam i ^ d.val) ≤
      ∑' k, (∑ d : Fin 17, (coeffs.getD d.val 0 : ℝ) * lam k ^ d.val) :=
    hF_summ.le_tsum i (fun k _ => hF_nn (lam k))
  have hgt := hF_gt (lam i) hge
  linarith

/-- Generic `D_6` 5-sector degree-16 dominant-eigenvalue & residual-tail extractor in canonical order
`[0: A1, 1: A2, 2: B, 3: E1, 4: E2]` (multiplicities `[1, 1, 2, 2, 2]`). -/
private lemma d6_deg16_extract_dominant_and_tail
    (lam : Fin 5 → ℕ → ℝ) (Z : ℕ → ℝ) (tbl : List (ℤ × ℤ × ℤ × ℤ × ℤ)) (eps : ℚ) (r_t : ℕ)
    (lo lo16_lo lo16_hi c1 c2 c3 c4 : ℚ)
    (hrt : 1 ≤ r_t)
    (hsumm : ∀ s : Fin 5, ∀ n : ℕ, 4 ≤ n → Summable (fun i => |lam s i| ^ n))
    (hZ_even : ∀ n : ℕ, Even n → 4 ≤ n →
      Z n = (∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) + 2 * (∑' i, lam 2 i ^ n) +
            2 * (∑' i, lam 3 i ^ n) + 2 * (∑' i, lam 4 i ^ n))
    (hmom16 : ∀ s : Fin 5, |(∑' i, lam s i ^ 16) - (d6Moment tbl s 16 : ℝ)| ≤ (d6SectorEps eps s : ℝ))
    (hcap1 : ∀ i, |lam 1 i| ^ 16 ≤ (c1 : ℝ)) (hcap2 : ∀ i, |lam 2 i| ^ 16 ≤ (c2 : ℝ))
    (hcap3 : ∀ i, |lam 3 i| ^ 16 ≤ (c3 : ℝ)) (hcap4 : ∀ i, |lam 4 i| ^ 16 ≤ (c4 : ℝ))
    (hc1 : (0 : ℚ) < c1) (hc2 : (0 : ℚ) < c2) (hc3 : (0 : ℚ) < c3) (hc4 : (0 : ℚ) < c4)
    (hlo_pos : (0 : ℚ) < lo) (hlo_hi_pos : (0 : ℚ) < lo16_hi)
    (hlo_lo_le : lo16_lo ≤ lo ^ 16) (hlo_le_hi : lo ^ 16 ≤ lo16_hi)
    (hm0_ge : lo16_lo ≤ d6Mass tbl eps 0)
    (hm1 : 0 ≤ d6Mass tbl eps 1) (hm2 : 0 ≤ d6Mass tbl eps 2)
    (hm3 : 0 ≤ d6Mass tbl eps 3) (hm4 : 0 ≤ d6Mass tbl eps 4)
    (hdom_lt1 : cappedMassQ (d6Mass tbl eps 0) lo16_hi r_t +
      (cappedMassQ (d6Mass tbl eps 1) c1 r_t + 2 * cappedMassQ (d6Mass tbl eps 2) c2 r_t +
       2 * cappedMassQ (d6Mass tbl eps 3) c3 r_t + 2 * cappedMassQ (d6Mass tbl eps 4) c4 r_t) < 1)
    (hZ_ge1 : 1 ≤ Z (16 * r_t)) :
    ∃ i₀ : ℕ, (lo : ℝ) < |lam 0 i₀| ∧
      (∀ r : ℕ, 1 ≤ r →
        Z (16 * r) - |lam 0 i₀| ^ (16 * r) ≤
          ((d6Mass tbl eps 0 - lo16_lo) ^ r +
            (cappedMassQ (d6Mass tbl eps 1) c1 r + 2 * cappedMassQ (d6Mass tbl eps 2) c2 r +
             2 * cappedMassQ (d6Mass tbl eps 3) c3 r + 2 * cappedMassQ (d6Mass tbl eps 4) c4 r) : ℚ)) := by
  have hpow16 : ∀ x : ℝ, x ^ 16 = |x| ^ 16 := fun x => by
    rw [show (16 : ℕ) = 2 * 8 by rfl, pow_mul, pow_mul, sq_abs]
  have hmass_le : ∀ s : Fin 5, ∑' i, |lam s i| ^ 16 ≤ (d6Mass tbl eps s : ℝ) := fun s => by
    have h := (abs_le.mp (hmom16 s)).2
    unfold d6Mass; push_cast
    simpa [hpow16] using (by linarith : ∑' i, lam s i ^ 16 ≤ (d6Moment tbl s 16 : ℝ) + (d6SectorEps eps s : ℝ))
  have hother : ∀ r : ℕ, 1 ≤ r →
      (∑' i, lam 1 i ^ (16 * r)) + 2 * (∑' i, lam 2 i ^ (16 * r)) +
      2 * (∑' i, lam 3 i ^ (16 * r)) + 2 * (∑' i, lam 4 i ^ (16 * r)) ≤
      ((cappedMassQ (d6Mass tbl eps 1) c1 r + 2 * cappedMassQ (d6Mass tbl eps 2) c2 r +
        2 * cappedMassQ (d6Mass tbl eps 3) c3 r + 2 * cappedMassQ (d6Mass tbl eps 4) c4 r : ℚ) : ℝ) := fun r hr => by
    have hbnd : ∀ (s : Fin 5) (c16 : ℚ), (0 : ℚ) < c16 → 0 ≤ d6Mass tbl eps s →
        (∀ i, |lam s i| ^ 16 ≤ (c16 : ℝ)) →
        ∑' i, lam s i ^ (16 * r) ≤ (cappedMassQ (d6Mass tbl eps s) c16 r : ℝ) := fun s c16 hc hm hcap => by
      have hcm := capped_mass_tsum (fun i => |lam s i| ^ 16)
        (by exact_mod_cast hc) (by exact_mod_cast hm)
        (fun i => pow_nonneg (abs_nonneg _) 16) hcap (hsumm s 16 (by omega)) (hmass_le s) hr
      have hrew : ∀ i, lam s i ^ (16 * r) = (|lam s i| ^ 16) ^ r := fun i => by rw [pow_mul, hpow16]
      simp_rw [hrew]; rw [cappedMassQ_cast]; exact hcm.2
    have h1 := hbnd 1 c1 hc1 hm1 hcap1
    have h2 := hbnd 2 c2 hc2 hm2 hcap2
    have h3 := hbnd 3 c3 hc3 hm3 hcap3
    have h4 := hbnd 4 c4 hc4 hm4 hcap4
    push_cast; linarith
  have hex_dom : ∃ i₀ : ℕ, (lo : ℝ) < |lam 0 i₀| := by
    by_contra hno; push Not at hno
    have hcap0 : ∀ i, |lam 0 i| ^ 16 ≤ (lo16_hi : ℝ) := fun i =>
      (pow_le_pow_left₀ (abs_nonneg _) (hno i) 16).trans (by exact_mod_cast hlo_le_hi)
    have hm0_nn : (0 : ℚ) ≤ d6Mass tbl eps 0 := by
      have hR : (0 : ℝ) ≤ (d6Mass tbl eps 0 : ℝ) :=
        le_trans (tsum_nonneg fun i => pow_nonneg (abs_nonneg _) 16) (hmass_le 0)
      exact_mod_cast hR
    have hcm0 := capped_mass_tsum (fun i => |lam 0 i| ^ 16)
      (by exact_mod_cast hlo_hi_pos) (by exact_mod_cast hm0_nn)
      (fun i => pow_nonneg (abs_nonneg _) 16) hcap0 (hsumm 0 16 (by omega)) (hmass_le 0) hrt
    have hS0 : ∑' i, lam 0 i ^ (16 * r_t) ≤ (cappedMassQ (d6Mass tbl eps 0) lo16_hi r_t : ℝ) := by
      have hrew : ∀ i, lam 0 i ^ (16 * r_t) = (|lam 0 i| ^ 16) ^ r_t := fun i => by rw [pow_mul, hpow16]
      simp_rw [hrew]; rw [cappedMassQ_cast]; exact hcm0.2
    have hOrt := hother r_t hrt
    have hZ_eq := hZ_even (16 * r_t) ⟨8 * r_t, by omega⟩ (by omega)
    have hlt1 : ((cappedMassQ (d6Mass tbl eps 0) lo16_hi r_t +
      (cappedMassQ (d6Mass tbl eps 1) c1 r_t + 2 * cappedMassQ (d6Mass tbl eps 2) c2 r_t +
       2 * cappedMassQ (d6Mass tbl eps 3) c3 r_t + 2 * cappedMassQ (d6Mass tbl eps 4) c4 r_t) : ℚ) : ℝ) < 1 := by
      exact_mod_cast hdom_lt1
    push_cast at hlt1 hOrt; linarith
  rcases hex_dom with ⟨i₀, hi₀⟩
  refine ⟨i₀, hi₀, fun r hr => ?_⟩
  let tRem : ℕ → ℝ := fun i => if i = i₀ then 0 else |lam 0 i| ^ 16
  have htRem_nn : ∀ i, 0 ≤ tRem i := fun i => by dsimp [tRem]; split_ifs <;> positivity
  have htRem_s : Summable tRem :=
    Summable.of_nonneg_of_le htRem_nn (fun i => by dsimp [tRem]; split_ifs <;> [positivity; exact le_rfl])
      (hsumm 0 16 (by omega))
  have htRem_sum : ∑' i, tRem i ≤ ((d6Mass tbl eps 0 - lo16_lo : ℚ) : ℝ) := by
    have hadd : (∑' i, tRem i) + |lam 0 i₀| ^ 16 = ∑' i, |lam 0 i| ^ 16 := by
      have hpt : ∀ i, tRem i + (if i = i₀ then |lam 0 i₀| ^ 16 else 0) = |lam 0 i| ^ 16 := fun i => by
        dsimp [tRem]; by_cases h : i = i₀ <;> simp [h]
      have h1s : Summable (fun i : ℕ => if i = i₀ then |lam 0 i₀| ^ 16 else 0) :=
        (hasSum_ite_eq i₀ (|lam 0 i₀| ^ 16)).summable
      have hsum_add := htRem_s.tsum_add h1s
      simp_rw [hpt] at hsum_add; rw [tsum_ite_eq] at hsum_add; exact hsum_add.symm
    have hi₀_16 : (lo16_lo : ℝ) ≤ |lam 0 i₀| ^ 16 :=
      le_trans (by exact_mod_cast hlo_lo_le) (pow_le_pow_left₀ (by exact_mod_cast hlo_pos.le) hi₀.le 16)
    have h0 := hmass_le 0
    push_cast; linarith
  have hdiff_nn : 0 ≤ ((d6Mass tbl eps 0 - lo16_lo : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ d6Mass tbl eps 0 - lo16_lo := sub_nonneg.mpr hm0_ge
    exact_mod_cast this
  have huncap := uncapped_mass_tsum tRem hdiff_nn htRem_nn htRem_s htRem_sum hr
  have hJ_split : (∑' i, lam 0 i ^ (16 * r)) - |lam 0 i₀| ^ (16 * r) = ∑' i, tRem i ^ r := by
    have hpt : ∀ i, tRem i ^ r + (if i = i₀ then |lam 0 i₀| ^ (16 * r) else 0) = lam 0 i ^ (16 * r) := fun i => by
      dsimp [tRem]
      by_cases h : i = i₀
      · subst h; simp only [↓reduceIte, zero_pow (by omega : r ≠ 0), zero_add]
        rw [pow_mul, ← hpow16, ← pow_mul]
      · simp only [h, ↓reduceIte, add_zero]
        rw [← hpow16, ← pow_mul]
    have h1s : Summable (fun i : ℕ => if i = i₀ then |lam 0 i₀| ^ (16 * r) else 0) :=
      (hasSum_ite_eq i₀ (|lam 0 i₀| ^ (16 * r))).summable
    have hsum_add := huncap.1.tsum_add h1s
    simp_rw [hpt] at hsum_add; rw [tsum_ite_eq] at hsum_add; linarith
  have hZ_eq := hZ_even (16 * r) ⟨8 * r, by omega⟩ (by omega)
  have hO := hother r hr
  push_cast at huncap hO ⊢
  linarith [huncap.2]

set_option maxHeartbeats 800000 in
/-- **Master Generic `D_6` Degree-16 Center Extractor**:
from `spin1_D6_sector_moments`, all 130 raw `n = 4..16` `D_6` trace boxes at `(b1, b2)`, a single
`L = 32 * r_s` trial vector, and pure-kernel ray/power/initial-bound checks, proves BOTH:
1. Center spatial defect `1 - S(16 * r_s, b2; D_*) ≤ P0`,
2. Center temporal defect `1 - T(32 * r_s, b2; D_*) ≤ Q0`, AND
3. Exact center ascending excited-state tail `∑_{k ≠ 0} exp(-b2 (ascEigs k - ascEigs 0)) ≤ rel_tail`! -/
theorem d6_deg16_center_seed_and_tail
    (D_star a : ℝ) (b1 b2 eps : ℚ) (r_s p_tr q_tr : ℕ)
    (hr_s : 1 ≤ r_s) (hb1 : (0 : ℚ) < b1) (hb2 : (0 : ℚ) < b2)
    (hq_tr : 0 < q_tr) (hqp_tr : q_tr ≤ p_tr)
    (hb_ratio : (b1 : ℝ) * ((p_tr : ℝ) / (q_tr : ℝ)) = (b2 : ℝ))
    (tbl1 tbl2 : List (ℤ × ℤ × ℤ × ℤ × ℤ))
    (rays1 rays2 : List (ℤ × ℚ × List ℤ))
    (lo1 lo1_lo lo1_hi c1_0 c1_1 c1_2 c1_3 c1_4 U_ceil : ℚ)
    (lo2 lo2_lo lo2_hi c2_0 c2_1 c2_2 c2_3 c2_4 rel_tail P0 Q0 : ℚ)
    (hrays1 : checkAll10Rays16 tbl1 eps rays1 = true)
    (hrays2 : checkAll10Rays16 tbl2 eps rays2 = true)
    (hpows1 : checkD6Pows16 lo1 lo1_lo lo1_hi rays1 c1_0 c1_1 c1_2 c1_3 c1_4 = true)
    (hpows2 : checkD6Pows16 lo2 lo2_lo lo2_hi rays2 c2_0 c2_1 c2_2 c2_3 c2_4 = true)
    (hinit : checkD6Initial16 tbl1 tbl2 eps r_s p_tr q_tr
      lo1_lo lo1_hi c1_0 c1_1 c1_2 c1_3 c1_4 U_ceil
      lo2_lo lo2_hi c2_1 c2_2 c2_3 c2_4 rel_tail P0 Q0 = true)
    -- 65 raw D6 trace enclosures at b1 (n = 4..16, seams I, Rz, Rx, rot6, rot6_2)
    (h1_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) D_star a rotI   (b1 : ℝ) - ((d6Raw5 tbl1 n).1 : ℝ)| ≤ (eps : ℝ))
    (h1_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) D_star a rotZ   (b1 : ℝ) - ((d6Raw5 tbl1 n).2.1 : ℝ)| ≤ (eps : ℝ))
    (h1_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) D_star a rotX   (b1 : ℝ) - ((d6Raw5 tbl1 n).2.2.1 : ℝ)| ≤ (eps : ℝ))
    (h1_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) D_star a rot6   (b1 : ℝ) - ((d6Raw5 tbl1 n).2.2.2.1 : ℝ)| ≤ (eps : ℝ))
    (h1_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) D_star a rot6_2 (b1 : ℝ) - ((d6Raw5 tbl1 n).2.2.2.2 : ℝ)| ≤ (eps : ℝ))
    -- 65 raw D6 trace enclosures at b2 (n = 4..16, seams I, Rz, Rx, rot6, rot6_2)
    (h2_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) D_star a rotI   (b2 : ℝ) - ((d6Raw5 tbl2 n).1 : ℝ)| ≤ (eps : ℝ))
    (h2_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) D_star a rotZ   (b2 : ℝ) - ((d6Raw5 tbl2 n).2.1 : ℝ)| ≤ (eps : ℝ))
    (h2_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) D_star a rotX   (b2 : ℝ) - ((d6Raw5 tbl2 n).2.2.1 : ℝ)| ≤ (eps : ℝ))
    (h2_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) D_star a rot6   (b2 : ℝ) - ((d6Raw5 tbl2 n).2.2.2.1 : ℝ)| ≤ (eps : ℝ))
    (h2_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) D_star a rot6_2 (b2 : ℝ) - ((d6Raw5 tbl2 n).2.2.2.2 : ℝ)| ≤ (eps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 16 * (2 * r_s))
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) D_star rotI).mulVec ψ) +
      (a * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0) :
    (1 - (spin1SpectralSystem D_star a).toPuritySystem1D.S (16 * r_s) (b2 : ℝ) ≤ (P0 : ℝ)) ∧
    (1 - (spin1SpectralSystem D_star a).toPuritySystem1D.T (2 * (16 * r_s)) (b2 : ℝ) ≤ (Q0 : ℝ)) ∧
    (let hH0 := H_spin1_shifted_isHermitian (2 * (16 * r_s)) (by omega) D_star a rotI
     let k0 : Fin (Fintype.card (Spin1Cfg (2 * (16 * r_s)))) := ⟨0, Fintype.card_pos⟩
     ∑ k ∈ Finset.univ.erase k0,
       Real.exp (-(b2 : ℝ) * (ascEigs hH0 k - ascEigs hH0 k0)) ≤ (rel_tail : ℝ)) := by
  -- Keep `n_trial` abstract throughout all `Fin (Fintype.card (Spin1Cfg n_trial))` steps!
  have hnt_eq : n_trial = 2 * (16 * r_s) := by omega
  let sys0 := spin1SpectralSystem D_star a
  let hH0 := H_spin1_shifted_isHermitian n_trial (by omega) D_star a rotI
  let k0 : Fin (Fintype.card (Spin1Cfg n_trial)) := ⟨0, Fintype.card_pos⟩
  have hE0_le : ascEigs hH0 k0 ≤ 0 :=
    spin1_ascEigs_ground_le_zero_of_rayleigh (by omega) D_star a rotI ψ hψ_nz hψ_le
  have hb1_R : (0 : ℝ) < (b1 : ℝ) := by exact_mod_cast hb1
  have hb2_R : (0 : ℝ) < (b2 : ℝ) := by exact_mod_cast hb2
  have hZnt_ge1 : ∀ b : ℝ, 0 < b → (1 : ℝ) ≤ sys0.Z (16 * (2 * r_s)) b := fun b hb => by
    rw [spin1SpectralSystem_Z_eq D_star a ⟨16 * r_s, by omega⟩ (by omega) hb,
      ← Z_spin1_congr_n hn_trial (by omega) (by omega), Z_spin1_eq_matZ_shifted]
    exact matZ_ge_one_of_ascEigs_le hH0 hb hE0_le
  -- Unpack pure-kernel boolean checks cleanly via `rcases`
  unfold checkAll10Rays16 at hrays1 hrays2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrays1 hrays2
  rcases hrays1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr1_0ps, hr1_0p⟩, hr1_0ns⟩, hr1_0n⟩, hr1_1ps⟩, hr1_1p⟩, hr1_1ns⟩, hr1_1n⟩, hr1_2ps⟩, hr1_2p⟩, hr1_2ns⟩, hr1_2n⟩, hr1_3ps⟩, hr1_3p⟩, hr1_3ns⟩, hr1_3n⟩, hr1_4ps⟩, hr1_4p⟩, hr1_4ns⟩, hr1_4n⟩
  rcases hrays2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr2_0ps, hr2_0p⟩, hr2_0ns⟩, hr2_0n⟩, hr2_1ps⟩, hr2_1p⟩, hr2_1ns⟩, hr2_1n⟩, hr2_2ps⟩, hr2_2p⟩, hr2_2ns⟩, hr2_2n⟩, hr2_3ps⟩, hr2_3p⟩, hr2_3ns⟩, hr2_3n⟩, hr2_4ps⟩, hr2_4p⟩, hr2_4ns⟩, hr2_4n⟩
  unfold checkD6Pows16 at hpows1 hpows2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpows1 hpows2
  rcases hpows1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo1_p, hlo1_lo_p⟩, hlo1_lo_le⟩, hlo1_hi_le⟩, _⟩, hc1_0_le⟩, hc1_1_p⟩, hc1_1_le⟩, hc1_2_p⟩, hc1_2_le⟩, hc1_3_p⟩, hc1_3_le⟩, hc1_4_p⟩, hc1_4_le⟩
  rcases hpows2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo2_p, hlo2_lo_p⟩, hlo2_lo_le⟩, hlo2_hi_le⟩, _⟩, _⟩, hc2_1_p⟩, hc2_1_le⟩, hc2_2_p⟩, hc2_2_le⟩, hc2_3_p⟩, hc2_3_le⟩, hc2_4_p⟩, hc2_4_le⟩
  unfold checkD6Initial16 at hinit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hinit
  rcases hinit with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdom1, hm1_0_ge⟩, hdom2⟩, hm2_0_ge⟩, hU_le⟩, hU1⟩, hrel_nn⟩, hpow_tr⟩, hP0_le⟩, hQ0_le⟩, htail2_nn⟩, hm1_1⟩, hm1_2⟩, hm1_3⟩, hm1_4⟩, hm2_1⟩, hm2_2⟩, hm2_3⟩, hm2_4⟩
  rcases spin1_D6_sector_moments D_star a hb1_R with ⟨lam1, hsumm1, h1I_eq, h1Z_eq, h1X_eq, h1R1_eq, h1R2_eq⟩
  rcases spin1_D6_sector_moments D_star a hb2_R with ⟨lam2, hsumm2, h2I_eq, h2Z_eq, h2X_eq, h2R1_eq, h2R2_eq⟩
  -- Project all 5 raw seams into the 5 canonical D6 sector moments via `d6_sector_error_from_raw`
  have hmom_of_raw : ∀ (lam : Fin 5 → ℕ → ℝ) (tbl : List (ℤ × ℤ × ℤ × ℤ × ℤ)),
      (∀ n, 4 ≤ n → n ≤ 16 → |((∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) + 2 * (∑' i, lam 2 i ^ n) + 2 * (∑' i, lam 3 i ^ n) + 2 * (∑' i, lam 4 i ^ n)) - ((d6Raw5 tbl n).1 : ℝ)| ≤ (eps : ℝ)) →
      (∀ n, 4 ≤ n → n ≤ 16 → |((∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) - 2 * (∑' i, lam 2 i ^ n) - 2 * (∑' i, lam 3 i ^ n) + 2 * (∑' i, lam 4 i ^ n)) - ((d6Raw5 tbl n).2.1 : ℝ)| ≤ (eps : ℝ)) →
      (∀ n, 4 ≤ n → n ≤ 16 → |((∑' i, lam 0 i ^ n) - (∑' i, lam 1 i ^ n)) - ((d6Raw5 tbl n).2.2.1 : ℝ)| ≤ (eps : ℝ)) →
      (∀ n, 4 ≤ n → n ≤ 16 → |((∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) - 2 * (∑' i, lam 2 i ^ n) + (∑' i, lam 3 i ^ n) - (∑' i, lam 4 i ^ n)) - ((d6Raw5 tbl n).2.2.2.1 : ℝ)| ≤ (eps : ℝ)) →
      (∀ n, 4 ≤ n → n ≤ 16 → |((∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) + 2 * (∑' i, lam 2 i ^ n) - (∑' i, lam 3 i ^ n) - (∑' i, lam 4 i ^ n)) - ((d6Raw5 tbl n).2.2.2.2 : ℝ)| ≤ (eps : ℝ)) →
      ∀ s : Fin 5, ∀ n : ℕ, 4 ≤ n → n ≤ 16 → |(∑' i, lam s i ^ n) - (d6Moment tbl s n : ℝ)| ≤ (d6SectorEps eps s : ℝ) := by
    intro lam tbl hI hZ hX hR1 hR2 s n h4 h16
    have herr := d6_sector_error_from_raw (hI n h4 h16) (hZ n h4 h16) (hX n h4 h16) (hR1 n h4 h16) (hR2 n h4 h16) s
    fin_cases s <;> simpa [d6Moment, d6SectorEps] using herr
  have hmom1 := hmom_of_raw lam1 tbl1
    (fun n h4 h16 => by rw [← h1I_eq n h4]; exact h1_I n h4 h16)
    (fun n h4 h16 => by rw [← h1Z_eq n h4]; exact h1_Z n h4 h16)
    (fun n h4 h16 => by rw [← h1X_eq n h4]; exact h1_X n h4 h16)
    (fun n h4 h16 => by rw [← h1R1_eq n h4]; exact h1_R1 n h4 h16)
    (fun n h4 h16 => by rw [← h1R2_eq n h4]; exact h1_R2 n h4 h16)
  have hmom2 := hmom_of_raw lam2 tbl2
    (fun n h4 h16 => by rw [← h2I_eq n h4]; exact h2_I n h4 h16)
    (fun n h4 h16 => by rw [← h2Z_eq n h4]; exact h2_Z n h4 h16)
    (fun n h4 h16 => by rw [← h2X_eq n h4]; exact h2_X n h4 h16)
    (fun n h4 h16 => by rw [← h2R1_eq n h4]; exact h2_R1 n h4 h16)
    (fun n h4 h16 => by rw [← h2R2_eq n h4]; exact h2_R2 n h4 h16)
  have hcap_from_rays : ∀ (lam : Fin 5 → ℕ → ℝ) (tbl : List (ℤ × ℤ × ℤ × ℤ × ℤ))
      (hs : ∀ s n, 4 ≤ n → Summable (fun i => |lam s i| ^ n))
      (hm : ∀ s n, 4 ≤ n → n ≤ 16 → |(∑' i, lam s i ^ n) - (d6Moment tbl s n : ℝ)| ≤ (d6SectorEps eps s : ℝ))
      (s : Fin 5) (rayP rayN : ℤ × ℚ × List ℤ) (c16 : ℚ),
      rayP.1 = 1 → rayN.1 = -1 →
      checkRay16 tbl eps s rayP = true → checkRay16 tbl eps s rayN = true →
      (max rayP.2.1 rayN.2.1) ^ 16 ≤ c16 →
      ∀ i, |lam s i| ^ 16 ≤ (c16 : ℝ) := fun lam tbl hs hm s rayP rayN c16 hsp hsn hcp hcn hle i => by
    have hP := polynomial_filter16_ray_tsum (lam s) tbl eps s rayP hcp (hs s) (hm s) i
    have hN := polynomial_filter16_ray_tsum (lam s) tbl eps s rayN hcn (hs s) (hm s) i
    rw [hsp] at hP; rw [hsn] at hN; push_cast at hP hN
    have habs : |lam s i| ≤ ((max rayP.2.1 rayN.2.1 : ℚ) : ℝ) := by
      push_cast; rw [abs_le]
      exact ⟨by linarith [le_max_right (rayP.2.1 : ℝ) (rayN.2.1 : ℝ)],
             by linarith [le_max_left (rayP.2.1 : ℝ) (rayN.2.1 : ℝ)]⟩
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 16).trans (by exact_mod_cast hle)
  -- Caps at b1 & b2 (using clean named hypotheses from `rcases`)
  have hc1_0 := hcap_from_rays lam1 tbl1 hsumm1 hmom1 0 _ _ c1_0 hr1_0ps hr1_0ns hr1_0p hr1_0n hc1_0_le
  have hc1_1 := hcap_from_rays lam1 tbl1 hsumm1 hmom1 1 _ _ c1_1 hr1_1ps hr1_1ns hr1_1p hr1_1n hc1_1_le
  have hc1_2 := hcap_from_rays lam1 tbl1 hsumm1 hmom1 2 _ _ c1_2 hr1_2ps hr1_2ns hr1_2p hr1_2n hc1_2_le
  have hc1_3 := hcap_from_rays lam1 tbl1 hsumm1 hmom1 3 _ _ c1_3 hr1_3ps hr1_3ns hr1_3p hr1_3n hc1_3_le
  have hc1_4 := hcap_from_rays lam1 tbl1 hsumm1 hmom1 4 _ _ c1_4 hr1_4ps hr1_4ns hr1_4p hr1_4n hc1_4_le
  have hc2_1 := hcap_from_rays lam2 tbl2 hsumm2 hmom2 1 _ _ c2_1 hr2_1ps hr2_1ns hr2_1p hr2_1n hc2_1_le
  have hc2_2 := hcap_from_rays lam2 tbl2 hsumm2 hmom2 2 _ _ c2_2 hr2_2ps hr2_2ns hr2_2p hr2_2n hc2_2_le
  have hc2_3 := hcap_from_rays lam2 tbl2 hsumm2 hmom2 3 _ _ c2_3 hr2_3ps hr2_3ns hr2_3p hr2_3n hc2_3_le
  have hc2_4 := hcap_from_rays lam2 tbl2 hsumm2 hmom2 4 _ _ c2_4 hr2_4ps hr2_4ns hr2_4p hr2_4n hc2_4_le
  have hlo1_hi_p : (0 : ℚ) < lo1_hi := lt_of_lt_of_le (lt_of_lt_of_le hlo1_lo_p hlo1_lo_le) hlo1_hi_le
  have hlo2_hi_p : (0 : ℚ) < lo2_hi := lt_of_lt_of_le (lt_of_lt_of_le hlo2_lo_p hlo2_lo_le) hlo2_hi_le
  -- 1. Dominant extraction at `b1` → `Z_{32 r_s}(b1) ≤ U_ceil` → exact excited tail `≤ rel_tail`
  have hdom1_res := d6_deg16_extract_dominant_and_tail lam1 (fun n => sys0.Z n (b1 : ℝ)) tbl1 eps (2 * r_s)
    lo1 lo1_lo lo1_hi c1_1 c1_2 c1_3 c1_4 (by omega) hsumm1
    (fun n hn h4 => by rw [spin1SpectralSystem_Z_eq _ _ hn h4 hb1_R]; exact h1I_eq n h4)
    (fun s => hmom1 s 16 (by omega) (by omega)) hc1_1 hc1_2 hc1_3 hc1_4
    hc1_1_p hc1_2_p hc1_3_p hc1_4_p hlo1_p hlo1_hi_p hlo1_lo_le hlo1_hi_le hm1_0_ge
    hm1_1 hm1_2 hm1_3 hm1_4 hdom1 (hZnt_ge1 (b1 : ℝ) hb1_R)
  rcases hdom1_res with ⟨i₀_1, _, htail1⟩
  have hZnt_le_U : ∑ k : Fin (Fintype.card (Spin1Cfg n_trial)),
      Real.exp (-(b1 : ℝ) * ascEigs hH0 k) ≤ (U_ceil : ℝ) := by
    rw [← matZ_eq_sum_ascEigs hH0 (b1 : ℝ), ← Z_spin1_eq_matZ_shifted,
      Z_spin1_congr_n hn_trial (by omega) (by omega),
      ← spin1SpectralSystem_Z_eq D_star a ⟨16 * r_s, by omega⟩ (by omega) hb1_R]
    have ht := htail1 (2 * r_s) (by omega)
    have hc_rt : |lam1 0 i₀_1| ^ (16 * (2 * r_s)) ≤ (c1_0 : ℝ) ^ (2 * r_s) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) 16) (hc1_0 i₀_1) (2 * r_s)
    have hU_R : ((c1_0 ^ (2 * r_s) + ((d6Mass tbl1 eps 0 - lo1_lo) ^ (2 * r_s) +
      (cappedMassQ (d6Mass tbl1 eps 1) c1_1 (2 * r_s) + 2 * cappedMassQ (d6Mass tbl1 eps 2) c1_2 (2 * r_s) +
       2 * cappedMassQ (d6Mass tbl1 eps 3) c1_3 (2 * r_s) + 2 * cappedMassQ (d6Mass tbl1 eps 4) c1_4 (2 * r_s))) : ℚ) : ℝ) ≤ (U_ceil : ℝ) := by
      exact_mod_cast hU_le
    push_cast at ht hU_R; linarith
  have htail_b2 :
      let hH := H_spin1_shifted_isHermitian (2 * (16 * r_s)) (by omega) D_star a rotI
      let k0' : Fin (Fintype.card (Spin1Cfg (2 * (16 * r_s)))) := ⟨0, Fintype.card_pos⟩
      ∑ k ∈ Finset.univ.erase k0',
        Real.exp (-(b2 : ℝ) * (ascEigs hH k - ascEigs hH k0')) ≤ (rel_tail : ℝ) := by
    have h := rel_tail_of_temp_transfer (ascEigs hH0) k0 (b := (b1 : ℝ)) (U := (U_ceil : ℝ))
      (R := (rel_tail : ℝ)) (p := p_tr) (q := q_tr) hb1_R hq_tr hqp_tr hE0_le
      (by exact_mod_cast hU1) (by exact_mod_cast hrel_nn) hZnt_le_U (by exact_mod_cast hpow_tr)
    rw [hb_ratio] at h
    exact rel_tail_congr_n hnt_eq (by omega) (by omega) D_star a (b2 : ℝ) (rel_tail : ℝ) h
  -- 2. Center temporal defect `1 - T(32 r_s, b2; D_*) ≤ Q0` via `spin1_T_transport_sharp` at `h = 0`!
  have hT_center : 1 - sys0.toPuritySystem1D.T (2 * (16 * r_s)) (b2 : ℝ) ≤ (Q0 : ℝ) := by
    have hT := spin1_T_transport_sharp ⟨16 * r_s, by omega⟩ (by omega) hb2_R
      (by exact_mod_cast hrel_nn) (show |D_star - D_star| ≤ (0 : ℝ) by simp) htail_b2
    simp only [mul_zero, Real.exp_zero, mul_one] at hT
    have hQ_R : (1 : ℝ) - (1 + (rel_tail : ℝ))⁻¹ ^ 2 ≤ (Q0 : ℝ) := by
      have h : ((1 - (1 + rel_tail)⁻¹ ^ 2 : ℚ) : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hQ0_le
      push_cast at h; exact h
    linarith
  -- 3. Dominant extraction at `b2` → center spatial defect `1 - S(16 r_s, b2; D_*) ≤ P0`
  have hdom2_res := d6_deg16_extract_dominant_and_tail lam2 (fun n => sys0.Z n (b2 : ℝ)) tbl2 eps (2 * r_s)
    lo2 lo2_lo lo2_hi c2_1 c2_2 c2_3 c2_4 (by omega) hsumm2
    (fun n hn h4 => by rw [spin1SpectralSystem_Z_eq _ _ hn h4 hb2_R]; exact h2I_eq n h4)
    (fun s => hmom2 s 16 (by omega) (by omega)) hc2_1 hc2_2 hc2_3 hc2_4
    hc2_1_p hc2_2_p hc2_3_p hc2_4_p hlo2_p hlo2_hi_p hlo2_lo_le hlo2_hi_le hm2_0_ge
    hm2_1 hm2_2 hm2_3 hm2_4 hdom2 (hZnt_ge1 (b2 : ℝ) hb2_R)
  have hS_center : 1 - sys0.toPuritySystem1D.S (16 * r_s) (b2 : ℝ) ≤ (P0 : ℝ) := by
    rcases hdom2_res with ⟨i₀, hi₀, htail2⟩
    have hpow16 : ∀ x : ℝ, x ^ 16 = |x| ^ 16 := fun x => by
      rw [show (16 : ℕ) = 2 * 8 by rfl, pow_mul, pow_mul, sq_abs]
    set tail_ns : ℚ := (d6Mass tbl2 eps 0 - lo2_lo) ^ r_s +
      (cappedMassQ (d6Mass tbl2 eps 1) c2_1 r_s + 2 * cappedMassQ (d6Mass tbl2 eps 2) c2_2 r_s +
       2 * cappedMassQ (d6Mass tbl2 eps 3) c2_3 r_s + 2 * cappedMassQ (d6Mass tbl2 eps 4) c2_4 r_s)
    have hres := htail2 r_s hr_s
    have hZ_ns_pos : 0 < sys0.Z (16 * r_s) (b2 : ℝ) := sys0.Z_pos ⟨8 * r_s, by omega⟩ (by omega) hb2_R
    have hZ_nt_ge_dom : |lam2 0 i₀| ^ (2 * (16 * r_s)) ≤ sys0.Z (2 * (16 * r_s)) (b2 : ℝ) := by
      rw [spin1SpectralSystem_Z_eq _ _ ⟨16 * r_s, by omega⟩ (by omega) hb2_R, h2I_eq (2 * (16 * r_s)) (by omega)]
      have h0 : |lam2 0 i₀| ^ (2 * (16 * r_s)) ≤ ∑' i, lam2 0 i ^ (2 * (16 * r_s)) := by
        have hrew : ∀ i, lam2 0 i ^ (2 * (16 * r_s)) = |lam2 0 i| ^ (2 * (16 * r_s)) := fun i => by
          rw [show 2 * (16 * r_s) = 16 * (2 * r_s) by omega, pow_mul, hpow16, ← pow_mul]
        simp_rw [hrew]
        exact (hsumm2 0 (2 * (16 * r_s)) (by omega)).le_tsum i₀ (fun k _ => pow_nonneg (abs_nonneg _) _)
      have hnn : ∀ s : Fin 5, 0 ≤ ∑' i, lam2 s i ^ (2 * (16 * r_s)) := fun s => by
        have hrew : ∀ i, lam2 s i ^ (2 * (16 * r_s)) = |lam2 s i| ^ (2 * (16 * r_s)) := fun i => by
          rw [show 2 * (16 * r_s) = 16 * (2 * r_s) by omega, pow_mul, hpow16, ← pow_mul]
        simp_rw [hrew]; exact tsum_nonneg fun k => pow_nonneg (abs_nonneg _) _
      linarith [hnn 1, hnn 2, hnn 3, hnn 4]
    have hlo16_pos : 0 < (lo2_lo : ℝ) := by exact_mod_cast hlo2_lo_p
    have hlo_ns_pos : 0 < (lo2_lo : ℝ) ^ r_s := pow_pos hlo16_pos r_s
    have hdom_ns_ge : (lo2_lo : ℝ) ^ r_s ≤ |lam2 0 i₀| ^ (16 * r_s) := by
      rw [pow_mul]
      have h16 : (lo2_lo : ℝ) ≤ |lam2 0 i₀| ^ 16 :=
        le_trans (by exact_mod_cast hlo2_lo_le) (pow_le_pow_left₀ (by exact_mod_cast hlo2_p.le) hi₀.le 16)
      exact pow_le_pow_left₀ hlo16_pos.le h16 r_s
    have hdom_ns_pos : 0 < |lam2 0 i₀| ^ (16 * r_s) := lt_of_lt_of_le hlo_ns_pos hdom_ns_ge
    have htail_nn : 0 ≤ (tail_ns : ℝ) := by exact_mod_cast htail2_nn
    have hrat_le : sys0.Z (16 * r_s) (b2 : ℝ) / |lam2 0 i₀| ^ (16 * r_s) ≤
        1 + (tail_ns : ℝ) / (lo2_lo : ℝ) ^ r_s := by
      have h1 : sys0.Z (16 * r_s) (b2 : ℝ) / |lam2 0 i₀| ^ (16 * r_s) =
          1 + (sys0.Z (16 * r_s) (b2 : ℝ) - |lam2 0 i₀| ^ (16 * r_s)) / |lam2 0 i₀| ^ (16 * r_s) := by
        rw [sub_div, div_self hdom_ns_pos.ne']; ring
      rw [h1]
      linarith [div_le_div_of_nonneg_right hres hdom_ns_pos.le,
        div_le_div_of_nonneg_left htail_nn hlo_ns_pos hdom_ns_ge]
    have hinv1 : (1 + (tail_ns : ℝ) / (lo2_lo : ℝ) ^ r_s)⁻¹ ≤
        |lam2 0 i₀| ^ (16 * r_s) / sys0.Z (16 * r_s) (b2 : ℝ) := by
      conv_rhs => rw [← inv_div]
      exact inv_anti₀ (div_pos hZ_ns_pos hdom_ns_pos) hrat_le
    have hS_ge : (1 + (tail_ns : ℝ) / (lo2_lo : ℝ) ^ r_s)⁻¹ ^ 2 ≤
        sys0.Z (2 * (16 * r_s)) (b2 : ℝ) / (sys0.Z (16 * r_s) (b2 : ℝ)) ^ 2 := by
      have hsq : (|lam2 0 i₀| ^ (16 * r_s) / sys0.Z (16 * r_s) (b2 : ℝ)) ^ 2 ≤
          sys0.Z (2 * (16 * r_s)) (b2 : ℝ) / (sys0.Z (16 * r_s) (b2 : ℝ)) ^ 2 := by
        rw [div_pow, ← pow_mul, mul_comm (16 * r_s) 2]
        exact div_le_div_of_nonneg_right hZ_nt_ge_dom (pow_nonneg hZ_ns_pos.le 2)
      exact (pow_le_pow_left₀ (by positivity) hinv1 2).trans hsq
    have hp_R : (1 : ℝ) - (1 + (tail_ns : ℝ) / (lo2_lo : ℝ) ^ r_s)⁻¹ ^ 2 ≤ (P0 : ℝ) := by
      have h : ((1 - (1 + tail_ns / lo2_lo ^ r_s)⁻¹ ^ 2 : ℚ) : ℝ) ≤ (P0 : ℝ) := by exact_mod_cast hP0_le
      push_cast at h; exact h
    unfold PuritySystem1D.S
    change 1 - sys0.Z (2 * (16 * r_s)) (b2 : ℝ) / (sys0.Z (16 * r_s) (b2 : ℝ)) ^ 2 ≤ (P0 : ℝ)
    linarith
  exact ⟨hS_center, hT_center, htail_b2⟩

/-! ## Section 2: Frozen `D = +3/8` Certificate Tables (`ε = 10⁻⁵` & `ε = 10⁻⁶`) -/

/-! ### Frozen Data & Pure-Kernel Checks for `d0375E5` (`eps = 1/100000`, `b = (20, 30)`, `r_s = 6`) -/

def d0375E5Eps : ℚ := ((1 : ℚ) / 100000)

def d0375E5Table1 : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
[
  (2446341267887, 83102, 41692521, 147462574359, 69052237),
  (22345, 55645463038, 1247064199, 9583054, 5691419446),
  (74968653945, 2808150, 311488301, 13372774968, 128098920),
  (2635209, 17468729675, 975804135, 73043471, 3992469774),
  (16727863677, 18282255, 601072740, 5022906018, 209969483),
  (23251858, 8415870691, 932663952, 187528075, 2947534658),
  (7404393537, 58316724, 783069672, 3036575280, 306175423),
  (76182131, 5107054223, 939994330, 314238977, 2328345320),
  (4469016184, 125283992, 883297771, 2255615015, 405577699),
  (157036090, 3572295204, 957437093, 431165965, 1946418425),
  (3180022542, 211685365, 938011266, 1859491346, 499683032),
  (252613190, 2744619910, 973943095, 531869001, 1699151748),
  (2494829823, 306773317, 968840396, 1626322620, 583920647)
]

def d0375E5Table2 : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
[
  (120997256123205, 757, 8344945, 1790699365616, 18145399),
  (106, 415084662772, 1390557641, 938104, 13577605937),
  (649092643016, 148808, 171883220, 48901433380, 45847337),
  (135276, 72992787371, 958972867, 19739125, 7975638981),
  (68388494477, 2471965, 460651240, 11253485296, 96200900),
  (3545504, 24385465372, 892526155, 81175016, 5055423662),
  (20112893102, 14082356, 683924931, 5283932360, 169322786),
  (21025359, 11504582292, 900068137, 175967094, 3543529738),
  (9406881003, 44338858, 817856202, 3375794706, 257930425),
  (62214314, 6709741196, 922810540, 282525442, 2701729464),
  (5626280472, 97358051, 893428874, 2519470041, 352280681),
  (126890298, 4501278991, 944796467, 386537956, 2196729919),
  (3893331951, 169772421, 936313599, 2053737010, 444315568)
]

def d0375E5Lo1 : ℚ := ((999999 : ℚ) / 1000000)
def d0375E5Lo2 : ℚ := ((499999 : ℚ) / 500000)

def d0375E5Rays1 : List (ℤ × ℚ × List ℤ) :=
[
  (1, ((31281 : ℚ) / 31250), [-254, -6471, 34580, 163923, -380173, -593238, 1000000]),
  (-1, ((606469 : ℚ) / 1000000), [449, -7557, -48024, 226107, 166317, -1000000, 663636]),
  (1, ((104601 : ℚ) / 125000), [-574, -490, 72804, 27737, -608049, -100528, 1000000]),
  (-1, ((177917 : ℚ) / 250000), [-104, -13186, 25004, 268777, -387869, -741246, 1000000]),
  (1, ((102689 : ℚ) / 200000), [135, 2725, -21501, -140478, 90193, 1000000, 946186]),
  (-1, ((718007 : ℚ) / 1000000), [-112, 493, 22506, -36202, -320178, 242838, 1000000]),
  (1, ((671827 : ℚ) / 1000000), [252, 12677, -19088, -298591, -98788, 1000000, 876524]),
  (-1, ((467391 : ℚ) / 500000), [-435, 7444, 55723, -170689, -506330, 513408, 1000000]),
  (1, ((33387 : ℚ) / 40000), [-199, -3588, 32368, 111325, -383072, -452719, 1000000]),
  (-1, ((597521 : ℚ) / 1000000), [177, -6963, -19621, 220480, -26289, -1000000, 934128])
]

def d0375E5Rays2 : List (ℤ × ℚ × List ℤ) :=
[
  (1, ((250387 : ℚ) / 250000), [-54, -3381, 25161, 131742, -352888, -551786, 1000000]),
  (-1, ((13373 : ℚ) / 20000), [79, -5152, -29333, 210058, 97586, -1000000, 733817]),
  (1, ((438617 : ℚ) / 500000), [-106, -1073, 47516, 46727, -529953, -167368, 1000000]),
  (-1, ((36903 : ℚ) / 50000), [-14, -6394, 11402, 215040, -292813, -764488, 1000000]),
  (1, ((582403 : ℚ) / 1000000), [14, 2404, -5612, -132148, -57349, 853045, 1000000]),
  (-1, ((772367 : ℚ) / 1000000), [-23, 1243, 14022, -69414, -264864, 413909, 1000000]),
  (1, ((17983 : ℚ) / 25000), [35, 6596, -10211, -243845, -103668, 1000000, 945338]),
  (-1, ((955371 : ℚ) / 1000000), [-78, 3443, 35666, -126335, -438189, 463917, 1000000]),
  (1, ((872367 : ℚ) / 1000000), [-42, -2235, 22328, 100106, -341414, -460546, 1000000]),
  (-1, ((164931 : ℚ) / 250000), [21, -4134, -6997, 185477, -88790, -943619, 1000000])
]

def d0375E5Lo1_16_lo : ℚ := ((62499 : ℚ) / 62500)
def d0375E5Lo1_16_hi : ℚ := ((999984001 : ℚ) / 1000000000)
def d0375E5Cap1_16_0 : ℚ := ((1015990637 : ℚ) / 1000000000)
def d0375E5Cap1_16_1 : ℚ := ((57811359 : ℚ) / 1000000000)
def d0375E5Cap1_16_2 : ℚ := ((4989521 : ℚ) / 1000000000)
def d0375E5Cap1_16_3 : ℚ := ((339911187 : ℚ) / 1000000000)
def d0375E5Cap1_16_4 : ℚ := ((55498149 : ℚ) / 1000000000)
def d0375E5Utrial_ceil : ℚ := ((120970139 : ℚ) / 100000000)

def d0375E5Lo2_16_lo : ℚ := ((31249 : ℚ) / 31250)
def d0375E5Lo2_16_hi : ℚ := ((999968001 : ℚ) / 1000000000)
def d0375E5Cap2_16_0 : ℚ := ((205011529 : ℚ) / 200000000)
def d0375E5Cap2_16_1 : ℚ := ((61491813 : ℚ) / 500000000)
def d0375E5Cap2_16_2 : ℚ := ((16039077 : ℚ) / 1000000000)
def d0375E5Cap2_16_3 : ℚ := ((120418407 : ℚ) / 250000000)
def d0375E5Cap2_16_4 : ℚ := ((112509103 : ℚ) / 1000000000)
def d0375E5RelTail   : ℚ := ((9602891 : ℚ) / 100000000)

def d0375E5P0 : ℚ := ((651079 : ℚ) / 10000000)
def d0375E5Q0 : ℚ := ((837771 : ℚ) / 5000000)
def d0375E5SqrtWitness : ℚ := ((129734495627 : ℚ) / 500000000000)

def d0375E5CenterChain : List (ℚ × ℚ) :=
  [
    (((651079 : ℚ) / 10000000), ((837771 : ℚ) / 5000000)),
    (((700971 : ℚ) / 10000000), ((1522707 : ℚ) / 10000000)),
    (((663089 : ℚ) / 10000000), ((1202117 : ℚ) / 10000000)),
    (((461513 : ℚ) / 10000000), ((628187 : ℚ) / 10000000)),
    (((149269 : ℚ) / 10000000), ((971 : ℚ) / 80000)),
    (((9331 : ℚ) / 10000000), ((1649 : ℚ) / 5000000))
  ]

theorem d0375E5_rays1_exact :
    checkAll10Rays16 d0375E5Table1 d0375E5Eps d0375E5Rays1 = true := by
  decide +kernel

theorem d0375E5_rays2_exact :
    checkAll10Rays16 d0375E5Table2 d0375E5Eps d0375E5Rays2 = true := by
  decide +kernel

theorem d0375E5_pows16_exact :
    checkD6Pows16 d0375E5Lo1 d0375E5Lo1_16_lo d0375E5Lo1_16_hi d0375E5Rays1
      d0375E5Cap1_16_0 d0375E5Cap1_16_1 d0375E5Cap1_16_2 d0375E5Cap1_16_3 d0375E5Cap1_16_4 = true ∧
    checkD6Pows16 d0375E5Lo2 d0375E5Lo2_16_lo d0375E5Lo2_16_hi d0375E5Rays2
      d0375E5Cap2_16_0 d0375E5Cap2_16_1 d0375E5Cap2_16_2 d0375E5Cap2_16_3 d0375E5Cap2_16_4 = true := by
  decide +kernel

theorem d0375E5_initial_bounds_exact :
    checkD6Initial16 d0375E5Table1 d0375E5Table2 d0375E5Eps 6 3 2
      d0375E5Lo1_16_lo d0375E5Lo1_16_hi d0375E5Cap1_16_0 d0375E5Cap1_16_1 d0375E5Cap1_16_2 d0375E5Cap1_16_3 d0375E5Cap1_16_4 d0375E5Utrial_ceil
      d0375E5Lo2_16_lo d0375E5Lo2_16_hi d0375E5Cap2_16_1 d0375E5Cap2_16_2 d0375E5Cap2_16_3 d0375E5Cap2_16_4 d0375E5RelTail
      d0375E5P0 d0375E5Q0 = true := by
  decide +kernel

theorem d0375E5_center_chain_exact : checkBootstrapChain d0375E5CenterChain = true := by
  decide +kernel


def d0375E5Sharp5Chain : List (ℚ × ℚ) :=
  [
    (((665119 : ℚ) / 10000000), ((846209 : ℚ) / 5000000)),
    (((727189 : ℚ) / 10000000), ((791211 : ℚ) / 5000000)),
    (((728187 : ℚ) / 10000000), ((1363269 : ℚ) / 10000000)),
    (((601547 : ℚ) / 10000000), ((454567 : ℚ) / 5000000)),
    (((300917 : ℚ) / 10000000), ((76603 : ℚ) / 2500000)),
    (((46673 : ℚ) / 10000000), ((479 : ℚ) / 200000))
  ]

def d0375E5Sharp6Chain : List (ℚ × ℚ) :=
  [
    (((169823 : ℚ) / 2500000), ((1709437 : ℚ) / 10000000)),
    (((377159 : ℚ) / 5000000), ((1645057 : ℚ) / 10000000)),
    (((800653 : ℚ) / 10000000), ((97037 : ℚ) / 625000)),
    (((24853 : ℚ) / 312500), ((682387 : ℚ) / 5000000)),
    (((672731 : ℚ) / 10000000), ((958339 : ℚ) / 10000000)),
    (((367977 : ℚ) / 10000000), ((364361 : ℚ) / 10000000)),
    (((1759 : ℚ) / 250000), ((17931 : ℚ) / 5000000))
  ]

theorem d0375E5_sharp5_seed_exact :
    checkSharpSeed 96 30 d0375E5P0 d0375E5RelTail d0375E5SqrtWitness ((1 : ℚ) / 500000)
      ((665119 : ℚ) / 10000000) ((846209 : ℚ) / 5000000) = true := by decide +kernel

theorem d0375E5_sharp6_seed_exact :
    checkSharpSeed 96 30 d0375E5P0 d0375E5RelTail d0375E5SqrtWitness ((1 : ℚ) / 250000)
      ((169823 : ℚ) / 2500000) ((1709437 : ℚ) / 10000000) = true := by decide +kernel

theorem d0375E5_sharp5_chain_exact : checkBootstrapChain d0375E5Sharp5Chain = true := by decide +kernel
theorem d0375E5_sharp6_chain_exact : checkBootstrapChain d0375E5Sharp6Chain = true := by decide +kernel

/-! ### Frozen Data & Pure-Kernel Checks for `d0375E6` (`eps = 1/1000000`, `b = (20, 27)`, `r_s = 5`) -/

def d0375E6Eps : ℚ := ((1 : ℚ) / 1000000)

def d0375E6Table1 : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
[
  (2446341267887, 83102, 41692521, 147462574359, 69052237),
  (22345, 55645463038, 1247064199, 9583054, 5691419446),
  (74968653945, 2808150, 311488301, 13372774968, 128098920),
  (2635209, 17468729675, 975804135, 73043471, 3992469774),
  (16727863677, 18282255, 601072740, 5022906018, 209969483),
  (23251858, 8415870691, 932663952, 187528075, 2947534658),
  (7404393537, 58316724, 783069672, 3036575280, 306175423),
  (76182131, 5107054223, 939994330, 314238977, 2328345320),
  (4469016184, 125283992, 883297771, 2255615015, 405577699),
  (157036090, 3572295204, 957437093, 431165965, 1946418425),
  (3180022542, 211685365, 938011266, 1859491346, 499683032),
  (252613190, 2744619910, 973943095, 531869001, 1699151748),
  (2494829823, 306773317, 968840396, 1626322620, 583920647)
]

def d0375E6Table2 : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
[
  (37540319950465, 3100, 13490643, 846682165378, 27095045),
  (526, 227155410589, 1345540602, 1883761, 10460223035),
  (339684825410, 359223, 205152051, 33142825536, 62399733),
  (329685, 47528506644, 963293560, 29227776, 6480235239),
  (44821748288, 4505450, 498206318, 8834082777, 121579987),
  (6233188, 17718799908, 903308021, 104348012, 4299269669),
  (14898894250, 21567901, 711126990, 4473857714, 202231999),
  (30936379, 9012441472, 910458091, 209364139, 3122754429),
  (7519479117, 60548976, 835464804, 2989542335, 295374168),
  (82130219, 5548495370, 931380131, 320616462, 2446725226),
  (4735742088, 122895959, 904798181, 2297855799, 391062540),
  (155987856, 3874914331, 951531933, 425146672, 2031413566),
  (3401070846, 202716258, 943950934, 1912233162, 481955508)
]

def d0375E6Lo1 : ℚ := ((999999 : ℚ) / 1000000)
def d0375E6Lo2 : ℚ := ((249999 : ℚ) / 250000)

def d0375E6Rays1 : List (ℤ × ℚ × List ℤ) :=
[
  (1, ((500481 : ℚ) / 500000), [-244, -6690, 33502, 167889, -374350, -605400, 1000000]),
  (-1, ((604889 : ℚ) / 1000000), [441, -7881, -46889, 229579, 157526, -1000000, 668187]),
  (1, ((418211 : ℚ) / 500000), [-578, -927, 72958, 34428, -608070, -114263, 1000000]),
  (-1, ((355519 : ℚ) / 500000), [-124, -13162, 26828, 266495, -395769, -731137, 1000000]),
  (1, ((126237 : ℚ) / 250000), [93, 3508, -13937, -150408, 10868, 960164, 1000000]),
  (-1, ((716091 : ℚ) / 1000000), [-81, 1733, 16773, -71290, -269905, 401588, 1000000]),
  (1, ((671381 : ℚ) / 1000000), [247, 12769, -18513, -299519, -102481, 1000000, 879137]),
  (-1, ((467329 : ℚ) / 500000), [-429, 7664, 55132, -174173, -503515, 521620, 1000000]),
  (1, ((52137 : ℚ) / 62500), [-188, -3977, 30860, 119502, -373710, -478957, 1000000]),
  (-1, ((595769 : ℚ) / 1000000), [166, -7191, -18070, 223459, -39347, -1000000, 945993])
]

def d0375E6Rays2 : List (ℤ × ℚ × List ℤ) :=
[
  (1, ((1001101 : ℚ) / 1000000), [-87, -4209, 27544, 142711, -360181, -569435, 1000000]),
  (-1, ((325333 : ℚ) / 500000), [136, -6034, -33857, 218337, 111882, -1000000, 713931]),
  (1, ((216533 : ℚ) / 250000), [-181, -1159, 54329, 45213, -554173, -155091, 1000000]),
  (-1, ((730029 : ℚ) / 1000000), [-28, -8052, 15002, 230895, -322132, -757025, 1000000]),
  (1, ((140079 : ℚ) / 250000), [24, 2802, -6878, -138857, -49680, 872777, 1000000]),
  (-1, ((756629 : ℚ) / 1000000), [-34, 1503, 14601, -74322, -264378, 428050, 1000000]),
  (1, ((176379 : ℚ) / 250000), [62, 8161, -11478, -260781, -109819, 1000000, 930066]),
  (-1, ((474517 : ℚ) / 500000), [-133, 4470, 40771, -140628, -457769, 483089, 1000000]),
  (1, ((861093 : ℚ) / 1000000), [-68, -2759, 24678, 108200, -351455, -473293, 1000000]),
  (-1, ((641677 : ℚ) / 1000000), [39, -5036, -8798, 199373, -86144, -965353, 1000000])
]

def d0375E6Lo1_16_lo : ℚ := ((62499 : ℚ) / 62500)
def d0375E6Lo1_16_hi : ℚ := ((999984001 : ℚ) / 1000000000)
def d0375E6Cap1_16_0 : ℚ := ((507751777 : ℚ) / 500000000)
def d0375E6Cap1_16_1 : ℚ := ((717327 : ℚ) / 12500000)
def d0375E6Cap1_16_2 : ℚ := ((47807 : ℚ) / 10000000)
def d0375E6Cap1_16_3 : ℚ := ((33919047 : ℚ) / 100000000)
def d0375E6Cap1_16_4 : ℚ := ((13746633 : ℚ) / 250000000)
def d0375E6Utrial_ceil : ℚ := ((5831759 : ℚ) / 5000000)

def d0375E6Lo2_16_lo : ℚ := ((999936001 : ℚ) / 1000000000)
def d0375E6Lo2_16_hi : ℚ := ((499968001 : ℚ) / 500000000)
def d0375E6Cap2_16_0 : ℚ := ((203552443 : ℚ) / 200000000)
def d0375E6Cap2_16_1 : ℚ := ((100310259 : ℚ) / 1000000000)
def d0375E6Cap2_16_2 : ℚ := ((5768963 : ℚ) / 500000000)
def d0375E6Cap2_16_3 : ℚ := ((433020391 : ℚ) / 1000000000)
def d0375E6Cap2_16_4 : ℚ := ((22842359 : ℚ) / 250000000)
def d0375E6RelTail   : ℚ := ((554967 : ℚ) / 6250000)

def d0375E6P0 : ℚ := ((74613 : ℚ) / 1000000)
def d0375E6Q0 : ℚ := ((391139 : ℚ) / 2500000)
def d0375E6SqrtWitness : ℚ := ((55693177531 : ℚ) / 200000000000)

def d0375E6CenterChain : List (ℚ × ℚ) :=
  [
    (((74613 : ℚ) / 1000000), ((391139 : ℚ) / 2500000)),
    (((738617 : ℚ) / 10000000), ((669331 : ℚ) / 5000000)),
    (((74847 : ℚ) / 1250000), ((873203 : ℚ) / 10000000)),
    (((57451 : ℚ) / 2000000), ((278499 : ℚ) / 10000000)),
    (((20427 : ℚ) / 5000000), ((3901 : ℚ) / 2000000))
  ]

theorem d0375E6_rays1_exact :
    checkAll10Rays16 d0375E6Table1 d0375E6Eps d0375E6Rays1 = true := by
  decide +kernel

theorem d0375E6_rays2_exact :
    checkAll10Rays16 d0375E6Table2 d0375E6Eps d0375E6Rays2 = true := by
  decide +kernel

theorem d0375E6_pows16_exact :
    checkD6Pows16 d0375E6Lo1 d0375E6Lo1_16_lo d0375E6Lo1_16_hi d0375E6Rays1
      d0375E6Cap1_16_0 d0375E6Cap1_16_1 d0375E6Cap1_16_2 d0375E6Cap1_16_3 d0375E6Cap1_16_4 = true ∧
    checkD6Pows16 d0375E6Lo2 d0375E6Lo2_16_lo d0375E6Lo2_16_hi d0375E6Rays2
      d0375E6Cap2_16_0 d0375E6Cap2_16_1 d0375E6Cap2_16_2 d0375E6Cap2_16_3 d0375E6Cap2_16_4 = true := by
  decide +kernel

theorem d0375E6_initial_bounds_exact :
    checkD6Initial16 d0375E6Table1 d0375E6Table2 d0375E6Eps 5 27 20
      d0375E6Lo1_16_lo d0375E6Lo1_16_hi d0375E6Cap1_16_0 d0375E6Cap1_16_1 d0375E6Cap1_16_2 d0375E6Cap1_16_3 d0375E6Cap1_16_4 d0375E6Utrial_ceil
      d0375E6Lo2_16_lo d0375E6Lo2_16_hi d0375E6Cap2_16_1 d0375E6Cap2_16_2 d0375E6Cap2_16_3 d0375E6Cap2_16_4 d0375E6RelTail
      d0375E6P0 d0375E6Q0 = true := by
  decide +kernel

theorem d0375E6_center_chain_exact : checkBootstrapChain d0375E6CenterChain = true := by
  decide +kernel


def d0375E6Sharp4Chain : List (ℚ × ℚ) :=
  [
    (((762911 : ℚ) / 10000000), ((791237 : ℚ) / 5000000)),
    (((384827 : ℚ) / 5000000), ((139931 : ℚ) / 1000000)),
    (((664957 : ℚ) / 10000000), ((502123 : ℚ) / 5000000)),
    (((379901 : ℚ) / 10000000), ((101199 : ℚ) / 2500000)),
    (((39769 : ℚ) / 5000000), ((8999 : ℚ) / 2000000))
  ]

def d0375E6Sharp5Chain : List (ℚ × ℚ) :=
  [
    (((19781 : ℚ) / 250000), ((161273 : ℚ) / 1000000)),
    (((103009 : ℚ) / 1250000), ((1508129 : ℚ) / 10000000)),
    (((15889 : ℚ) / 200000), ((1282261 : ℚ) / 10000000)),
    (((125047 : ℚ) / 2000000), ((203579 : ℚ) / 2500000)),
    (((2849 : ℚ) / 100000), ((120907 : ℚ) / 5000000)),
    (((1839 : ℚ) / 500000), ((14609 : ℚ) / 10000000))
  ]

theorem d0375E6_sharp4_seed_exact :
    checkSharpSeed 80 27 d0375E6P0 d0375E6RelTail d0375E6SqrtWitness ((3 : ℚ) / 1000000)
      ((762911 : ℚ) / 10000000) ((791237 : ℚ) / 5000000) = true := by decide +kernel

theorem d0375E6_sharp5_seed_exact :
    checkSharpSeed 80 27 d0375E6P0 d0375E6RelTail d0375E6SqrtWitness ((1 : ℚ) / 125000)
      ((19781 : ℚ) / 250000) ((161273 : ℚ) / 1000000) = true := by decide +kernel

theorem d0375E6_sharp4_chain_exact : checkBootstrapChain d0375E6Sharp4Chain = true := by decide +kernel
theorem d0375E6_sharp5_chain_exact : checkBootstrapChain d0375E6Sharp5Chain = true := by decide +kernel

/-! ## Section 3: End-to-End Physical `H_spin1` Gap Theorems at & around `D = +3/8` -/

theorem d0375e5_physical_spin1_gap_3072
    (h1_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.2.2 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.2.2 : ℝ)| ≤ (d0375E5Eps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 192)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (3 / 8) rotI).mulVec ψ) +
      (d0375Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {L : ℕ} (hL_even : Even L) (hL_ge : 3072 ≤ L) :
    let hH := H_spin1_isHermitian L (by omega) (3 / 8) rotI
    ∃ k₀ : Spin1Cfg L,
      (∀ k : Spin1Cfg L, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      (∀ k : Spin1Cfg L, k ≠ k₀ → Real.log 20 / 960 < hH.eigenvalues k - hH.eigenvalues k₀) := by
  have hctr := d6_deg16_center_seed_and_tail (3 / 8) d0375Shift 20 30 d0375E5Eps 6 3 2
    (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    d0375E5Table1 d0375E5Table2 d0375E5Rays1 d0375E5Rays2
    d0375E5Lo1 d0375E5Lo1_16_lo d0375E5Lo1_16_hi d0375E5Cap1_16_0 d0375E5Cap1_16_1 d0375E5Cap1_16_2 d0375E5Cap1_16_3 d0375E5Cap1_16_4 d0375E5Utrial_ceil
    d0375E5Lo2 d0375E5Lo2_16_lo d0375E5Lo2_16_hi d0375E5Cap2_16_0 d0375E5Cap2_16_1 d0375E5Cap2_16_2 d0375E5Cap2_16_3 d0375E5Cap2_16_4 d0375E5RelTail
    d0375E5P0 d0375E5Q0
    d0375E5_rays1_exact d0375E5_rays2_exact d0375E5_pows16_exact.1 d0375E5_pows16_exact.2 d0375E5_initial_bounds_exact
    (by simpa using h1_I) (by simpa using h1_Z) (by simpa using h1_X) (by simpa using h1_R1) (by simpa using h1_R2)
    (by simpa using h2_I) (by simpa using h2_Z) (by simpa using h2_X) (by simpa using h2_R1) (by simpa using h2_R2)
    (by omega) ψ hψ_nz hψ_le
  have hgap := spin1_bootstrap_chain_gap (n0 := 96) ⟨48, by omega⟩ (by omega) (b0 := 30) (by norm_num)
    d0375E5CenterChain.tail d0375E5_center_chain_exact (3 / 8) d0375Shift
    (by simpa [d0375E5P0] using hctr.1) (by simpa [d0375E5Q0] using hctr.2.1) hL_even
    (by rw [show 96 * 2 ^ d0375E5CenterChain.tail.length = 3072 by rfl]; exact hL_ge)
  rw [show (30 : ℝ) * (2 : ℝ) ^ d0375E5CenterChain.tail.length = 960 by
    rw [show d0375E5CenterChain.tail.length = 5 by rfl]; norm_num] at hgap
  exact hgap

theorem d0375e5_physical_spin1_charpoly_gap_3072
    (h1_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.2.2 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.2.2 : ℝ)| ≤ (d0375E5Eps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 192)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (3 / 8) rotI).mulVec ψ) +
      (d0375Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {L : ℕ} (hL_even : Even L) (hL_ge : 3072 ≤ L) :
    ∃ (E₀ : ℝ) (rest : Multiset ℝ),
      (H_spin1 L (by omega) (3 / 8) rotI).charpoly.roots = E₀ ::ₘ rest ∧
      rest.card + 1 = 3 ^ L ∧
      ∀ E ∈ rest, Real.log 20 / 960 < E - E₀ := by
  have hctr := d6_deg16_center_seed_and_tail (3 / 8) d0375Shift 20 30 d0375E5Eps 6 3 2
    (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    d0375E5Table1 d0375E5Table2 d0375E5Rays1 d0375E5Rays2
    d0375E5Lo1 d0375E5Lo1_16_lo d0375E5Lo1_16_hi d0375E5Cap1_16_0 d0375E5Cap1_16_1 d0375E5Cap1_16_2 d0375E5Cap1_16_3 d0375E5Cap1_16_4 d0375E5Utrial_ceil
    d0375E5Lo2 d0375E5Lo2_16_lo d0375E5Lo2_16_hi d0375E5Cap2_16_0 d0375E5Cap2_16_1 d0375E5Cap2_16_2 d0375E5Cap2_16_3 d0375E5Cap2_16_4 d0375E5RelTail
    d0375E5P0 d0375E5Q0
    d0375E5_rays1_exact d0375E5_rays2_exact d0375E5_pows16_exact.1 d0375E5_pows16_exact.2 d0375E5_initial_bounds_exact
    (by simpa using h1_I) (by simpa using h1_Z) (by simpa using h1_X) (by simpa using h1_R1) (by simpa using h1_R2)
    (by simpa using h2_I) (by simpa using h2_Z) (by simpa using h2_X) (by simpa using h2_R1) (by simpa using h2_R2)
    (by omega) ψ hψ_nz hψ_le
  have hgap := spin1_bootstrap_chain_charpoly_gap (n0 := 96) ⟨48, by omega⟩ (by omega) (b0 := 30) (by norm_num)
    d0375E5CenterChain.tail d0375E5_center_chain_exact (3 / 8) d0375Shift
    (by simpa [d0375E5P0] using hctr.1) (by simpa [d0375E5Q0] using hctr.2.1) hL_even
    (by rw [show 96 * 2 ^ d0375E5CenterChain.tail.length = 3072 by rfl]; exact hL_ge)
  rw [show (30 : ℝ) * (2 : ℝ) ^ d0375E5CenterChain.tail.length = 960 by
    rw [show d0375E5CenterChain.tail.length = 5 by rfl]; norm_num] at hgap
  exact hgap

theorem d0375e5_sharp_interval_2e6_gap_3072
    (h1_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.2.2 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.2.2 : ℝ)| ≤ (d0375E5Eps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 192)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (3 / 8) rotI).mulVec ψ) +
      (d0375Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - 3 / 8| ≤ (1 / 500000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 3072 ≤ L) :
    let hH := H_spin1_isHermitian L (by omega) D rotI
    ∃ k₀ : Spin1Cfg L,
      (∀ k : Spin1Cfg L, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      (∀ k : Spin1Cfg L, k ≠ k₀ → Real.log 20 / 960 < hH.eigenvalues k - hH.eigenvalues k₀) := by
  have hctr := d6_deg16_center_seed_and_tail (3 / 8) d0375Shift 20 30 d0375E5Eps 6 3 2
    (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    d0375E5Table1 d0375E5Table2 d0375E5Rays1 d0375E5Rays2
    d0375E5Lo1 d0375E5Lo1_16_lo d0375E5Lo1_16_hi d0375E5Cap1_16_0 d0375E5Cap1_16_1 d0375E5Cap1_16_2 d0375E5Cap1_16_3 d0375E5Cap1_16_4 d0375E5Utrial_ceil
    d0375E5Lo2 d0375E5Lo2_16_lo d0375E5Lo2_16_hi d0375E5Cap2_16_0 d0375E5Cap2_16_1 d0375E5Cap2_16_2 d0375E5Cap2_16_3 d0375E5Cap2_16_4 d0375E5RelTail
    d0375E5P0 d0375E5Q0
    d0375E5_rays1_exact d0375E5_rays2_exact d0375E5_pows16_exact.1 d0375E5_pows16_exact.2 d0375E5_initial_bounds_exact
    (by simpa using h1_I) (by simpa using h1_Z) (by simpa using h1_X) (by simpa using h1_R1) (by simpa using h1_R2)
    (by simpa using h2_I) (by simpa using h2_Z) (by simpa using h2_X) (by simpa using h2_R1) (by simpa using h2_R2)
    (by omega) ψ hψ_nz hψ_le
  have hctr_S := hctr.1
  rw [show ((30 : ℚ) : ℝ) = (30 : ℝ) by norm_num] at hctr_S
  have hctr_tail := hctr.2.2
  rw [show ((30 : ℚ) : ℝ) = (30 : ℝ) by norm_num] at hctr_tail
  have hseed := spin1_sharpened_interval_seed (n0 := 96) ⟨48, by omega⟩ (by omega)
    30 d0375E5P0 d0375E5RelTail d0375E5SqrtWitness (((1 : ℚ) / 500000))
    (((665119 : ℚ) / 10000000)) (((846209 : ℚ) / 5000000))
    d0375E5_sharp5_seed_exact (3 / 8) D d0375Shift (by push_cast; exact hD) hctr_S hctr_tail
  have hgap := spin1_bootstrap_chain_gap (n0 := 96) ⟨48, by omega⟩ (by omega) (b0 := 30) (by norm_num)
    d0375E5Sharp5Chain.tail d0375E5_sharp5_chain_exact D d0375Shift hseed.1 hseed.2 hL_even
    (by rw [show 96 * 2 ^ d0375E5Sharp5Chain.tail.length = 3072 by rfl]; exact hL_ge)
  rw [show (30 : ℝ) * (2 : ℝ) ^ d0375E5Sharp5Chain.tail.length = 960 by
    rw [show d0375E5Sharp5Chain.tail.length = 5 by rfl]; norm_num] at hgap
  exact hgap

theorem d0375e5_sharp_interval_2e6_charpoly_gap_3072
    (h1_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.2.2 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.2.2 : ℝ)| ≤ (d0375E5Eps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 192)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (3 / 8) rotI).mulVec ψ) +
      (d0375Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - 3 / 8| ≤ (1 / 500000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 3072 ≤ L) :
    ∃ (E₀ : ℝ) (rest : Multiset ℝ),
      (H_spin1 L (by omega) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
      rest.card + 1 = 3 ^ L ∧
      ∀ E ∈ rest, Real.log 20 / 960 < E - E₀ := by
  have hctr := d6_deg16_center_seed_and_tail (3 / 8) d0375Shift 20 30 d0375E5Eps 6 3 2
    (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    d0375E5Table1 d0375E5Table2 d0375E5Rays1 d0375E5Rays2
    d0375E5Lo1 d0375E5Lo1_16_lo d0375E5Lo1_16_hi d0375E5Cap1_16_0 d0375E5Cap1_16_1 d0375E5Cap1_16_2 d0375E5Cap1_16_3 d0375E5Cap1_16_4 d0375E5Utrial_ceil
    d0375E5Lo2 d0375E5Lo2_16_lo d0375E5Lo2_16_hi d0375E5Cap2_16_0 d0375E5Cap2_16_1 d0375E5Cap2_16_2 d0375E5Cap2_16_3 d0375E5Cap2_16_4 d0375E5RelTail
    d0375E5P0 d0375E5Q0
    d0375E5_rays1_exact d0375E5_rays2_exact d0375E5_pows16_exact.1 d0375E5_pows16_exact.2 d0375E5_initial_bounds_exact
    (by simpa using h1_I) (by simpa using h1_Z) (by simpa using h1_X) (by simpa using h1_R1) (by simpa using h1_R2)
    (by simpa using h2_I) (by simpa using h2_Z) (by simpa using h2_X) (by simpa using h2_R1) (by simpa using h2_R2)
    (by omega) ψ hψ_nz hψ_le
  have hctr_S := hctr.1
  rw [show ((30 : ℚ) : ℝ) = (30 : ℝ) by norm_num] at hctr_S
  have hctr_tail := hctr.2.2
  rw [show ((30 : ℚ) : ℝ) = (30 : ℝ) by norm_num] at hctr_tail
  have hseed := spin1_sharpened_interval_seed (n0 := 96) ⟨48, by omega⟩ (by omega)
    30 d0375E5P0 d0375E5RelTail d0375E5SqrtWitness (((1 : ℚ) / 500000))
    (((665119 : ℚ) / 10000000)) (((846209 : ℚ) / 5000000))
    d0375E5_sharp5_seed_exact (3 / 8) D d0375Shift (by push_cast; exact hD) hctr_S hctr_tail
  have hgap := spin1_bootstrap_chain_charpoly_gap (n0 := 96) ⟨48, by omega⟩ (by omega) (b0 := 30) (by norm_num)
    d0375E5Sharp5Chain.tail d0375E5_sharp5_chain_exact D d0375Shift hseed.1 hseed.2 hL_even
    (by rw [show 96 * 2 ^ d0375E5Sharp5Chain.tail.length = 3072 by rfl]; exact hL_ge)
  rw [show (30 : ℝ) * (2 : ℝ) ^ d0375E5Sharp5Chain.tail.length = 960 by
    rw [show d0375E5Sharp5Chain.tail.length = 5 by rfl]; norm_num] at hgap
  exact hgap

theorem d0375e5_sharp_interval_4e6_gap_6144
    (h1_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.2.2 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.2.2 : ℝ)| ≤ (d0375E5Eps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 192)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (3 / 8) rotI).mulVec ψ) +
      (d0375Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - 3 / 8| ≤ (1 / 250000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 6144 ≤ L) :
    let hH := H_spin1_isHermitian L (by omega) D rotI
    ∃ k₀ : Spin1Cfg L,
      (∀ k : Spin1Cfg L, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      (∀ k : Spin1Cfg L, k ≠ k₀ → Real.log 20 / 1920 < hH.eigenvalues k - hH.eigenvalues k₀) := by
  have hctr := d6_deg16_center_seed_and_tail (3 / 8) d0375Shift 20 30 d0375E5Eps 6 3 2
    (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    d0375E5Table1 d0375E5Table2 d0375E5Rays1 d0375E5Rays2
    d0375E5Lo1 d0375E5Lo1_16_lo d0375E5Lo1_16_hi d0375E5Cap1_16_0 d0375E5Cap1_16_1 d0375E5Cap1_16_2 d0375E5Cap1_16_3 d0375E5Cap1_16_4 d0375E5Utrial_ceil
    d0375E5Lo2 d0375E5Lo2_16_lo d0375E5Lo2_16_hi d0375E5Cap2_16_0 d0375E5Cap2_16_1 d0375E5Cap2_16_2 d0375E5Cap2_16_3 d0375E5Cap2_16_4 d0375E5RelTail
    d0375E5P0 d0375E5Q0
    d0375E5_rays1_exact d0375E5_rays2_exact d0375E5_pows16_exact.1 d0375E5_pows16_exact.2 d0375E5_initial_bounds_exact
    (by simpa using h1_I) (by simpa using h1_Z) (by simpa using h1_X) (by simpa using h1_R1) (by simpa using h1_R2)
    (by simpa using h2_I) (by simpa using h2_Z) (by simpa using h2_X) (by simpa using h2_R1) (by simpa using h2_R2)
    (by omega) ψ hψ_nz hψ_le
  have hctr_S := hctr.1
  rw [show ((30 : ℚ) : ℝ) = (30 : ℝ) by norm_num] at hctr_S
  have hctr_tail := hctr.2.2
  rw [show ((30 : ℚ) : ℝ) = (30 : ℝ) by norm_num] at hctr_tail
  have hseed := spin1_sharpened_interval_seed (n0 := 96) ⟨48, by omega⟩ (by omega)
    30 d0375E5P0 d0375E5RelTail d0375E5SqrtWitness (((1 : ℚ) / 250000))
    (((169823 : ℚ) / 2500000)) (((1709437 : ℚ) / 10000000))
    d0375E5_sharp6_seed_exact (3 / 8) D d0375Shift (by push_cast; exact hD) hctr_S hctr_tail
  have hgap := spin1_bootstrap_chain_gap (n0 := 96) ⟨48, by omega⟩ (by omega) (b0 := 30) (by norm_num)
    d0375E5Sharp6Chain.tail d0375E5_sharp6_chain_exact D d0375Shift hseed.1 hseed.2 hL_even
    (by rw [show 96 * 2 ^ d0375E5Sharp6Chain.tail.length = 6144 by rfl]; exact hL_ge)
  rw [show (30 : ℝ) * (2 : ℝ) ^ d0375E5Sharp6Chain.tail.length = 1920 by
    rw [show d0375E5Sharp6Chain.tail.length = 6 by rfl]; norm_num] at hgap
  exact hgap

theorem d0375e5_sharp_interval_4e6_charpoly_gap_6144
    (h1_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h1_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (20 : ℝ) - ((d6Raw5 d0375E5Table1 n).2.2.2.2 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.2.1 : ℝ)| ≤ (d0375E5Eps : ℝ))
    (h2_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (30 : ℝ) - ((d6Raw5 d0375E5Table2 n).2.2.2.2 : ℝ)| ≤ (d0375E5Eps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 192)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (3 / 8) rotI).mulVec ψ) +
      (d0375Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - 3 / 8| ≤ (1 / 250000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 6144 ≤ L) :
    ∃ (E₀ : ℝ) (rest : Multiset ℝ),
      (H_spin1 L (by omega) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
      rest.card + 1 = 3 ^ L ∧
      ∀ E ∈ rest, Real.log 20 / 1920 < E - E₀ := by
  have hctr := d6_deg16_center_seed_and_tail (3 / 8) d0375Shift 20 30 d0375E5Eps 6 3 2
    (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    d0375E5Table1 d0375E5Table2 d0375E5Rays1 d0375E5Rays2
    d0375E5Lo1 d0375E5Lo1_16_lo d0375E5Lo1_16_hi d0375E5Cap1_16_0 d0375E5Cap1_16_1 d0375E5Cap1_16_2 d0375E5Cap1_16_3 d0375E5Cap1_16_4 d0375E5Utrial_ceil
    d0375E5Lo2 d0375E5Lo2_16_lo d0375E5Lo2_16_hi d0375E5Cap2_16_0 d0375E5Cap2_16_1 d0375E5Cap2_16_2 d0375E5Cap2_16_3 d0375E5Cap2_16_4 d0375E5RelTail
    d0375E5P0 d0375E5Q0
    d0375E5_rays1_exact d0375E5_rays2_exact d0375E5_pows16_exact.1 d0375E5_pows16_exact.2 d0375E5_initial_bounds_exact
    (by simpa using h1_I) (by simpa using h1_Z) (by simpa using h1_X) (by simpa using h1_R1) (by simpa using h1_R2)
    (by simpa using h2_I) (by simpa using h2_Z) (by simpa using h2_X) (by simpa using h2_R1) (by simpa using h2_R2)
    (by omega) ψ hψ_nz hψ_le
  have hctr_S := hctr.1
  rw [show ((30 : ℚ) : ℝ) = (30 : ℝ) by norm_num] at hctr_S
  have hctr_tail := hctr.2.2
  rw [show ((30 : ℚ) : ℝ) = (30 : ℝ) by norm_num] at hctr_tail
  have hseed := spin1_sharpened_interval_seed (n0 := 96) ⟨48, by omega⟩ (by omega)
    30 d0375E5P0 d0375E5RelTail d0375E5SqrtWitness (((1 : ℚ) / 250000))
    (((169823 : ℚ) / 2500000)) (((1709437 : ℚ) / 10000000))
    d0375E5_sharp6_seed_exact (3 / 8) D d0375Shift (by push_cast; exact hD) hctr_S hctr_tail
  have hgap := spin1_bootstrap_chain_charpoly_gap (n0 := 96) ⟨48, by omega⟩ (by omega) (b0 := 30) (by norm_num)
    d0375E5Sharp6Chain.tail d0375E5_sharp6_chain_exact D d0375Shift hseed.1 hseed.2 hL_even
    (by rw [show 96 * 2 ^ d0375E5Sharp6Chain.tail.length = 6144 by rfl]; exact hL_ge)
  rw [show (30 : ℝ) * (2 : ℝ) ^ d0375E5Sharp6Chain.tail.length = 1920 by
    rw [show d0375E5Sharp6Chain.tail.length = 6 by rfl]; norm_num] at hgap
  exact hgap

theorem d0375e6_physical_spin1_gap_1280
    (h1_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.2.2 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.2.2 : ℝ)| ≤ (d0375E6Eps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 160)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (3 / 8) rotI).mulVec ψ) +
      (d0375Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {L : ℕ} (hL_even : Even L) (hL_ge : 1280 ≤ L) :
    let hH := H_spin1_isHermitian L (by omega) (3 / 8) rotI
    ∃ k₀ : Spin1Cfg L,
      (∀ k : Spin1Cfg L, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      (∀ k : Spin1Cfg L, k ≠ k₀ → Real.log 20 / 432 < hH.eigenvalues k - hH.eigenvalues k₀) := by
  have hctr := d6_deg16_center_seed_and_tail (3 / 8) d0375Shift 20 27 d0375E6Eps 5 27 20
    (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    d0375E6Table1 d0375E6Table2 d0375E6Rays1 d0375E6Rays2
    d0375E6Lo1 d0375E6Lo1_16_lo d0375E6Lo1_16_hi d0375E6Cap1_16_0 d0375E6Cap1_16_1 d0375E6Cap1_16_2 d0375E6Cap1_16_3 d0375E6Cap1_16_4 d0375E6Utrial_ceil
    d0375E6Lo2 d0375E6Lo2_16_lo d0375E6Lo2_16_hi d0375E6Cap2_16_0 d0375E6Cap2_16_1 d0375E6Cap2_16_2 d0375E6Cap2_16_3 d0375E6Cap2_16_4 d0375E6RelTail
    d0375E6P0 d0375E6Q0
    d0375E6_rays1_exact d0375E6_rays2_exact d0375E6_pows16_exact.1 d0375E6_pows16_exact.2 d0375E6_initial_bounds_exact
    (by simpa using h1_I) (by simpa using h1_Z) (by simpa using h1_X) (by simpa using h1_R1) (by simpa using h1_R2)
    (by simpa using h2_I) (by simpa using h2_Z) (by simpa using h2_X) (by simpa using h2_R1) (by simpa using h2_R2)
    (by omega) ψ hψ_nz hψ_le
  have hgap := spin1_bootstrap_chain_gap (n0 := 80) ⟨40, by omega⟩ (by omega) (b0 := 27) (by norm_num)
    d0375E6CenterChain.tail d0375E6_center_chain_exact (3 / 8) d0375Shift
    (by simpa [d0375E6P0] using hctr.1) (by simpa [d0375E6Q0] using hctr.2.1) hL_even
    (by rw [show 80 * 2 ^ d0375E6CenterChain.tail.length = 1280 by rfl]; exact hL_ge)
  rw [show (27 : ℝ) * (2 : ℝ) ^ d0375E6CenterChain.tail.length = 432 by
    rw [show d0375E6CenterChain.tail.length = 4 by rfl]; norm_num] at hgap
  exact hgap

theorem d0375e6_physical_spin1_charpoly_gap_1280
    (h1_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.2.2 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.2.2 : ℝ)| ≤ (d0375E6Eps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 160)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (3 / 8) rotI).mulVec ψ) +
      (d0375Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {L : ℕ} (hL_even : Even L) (hL_ge : 1280 ≤ L) :
    ∃ (E₀ : ℝ) (rest : Multiset ℝ),
      (H_spin1 L (by omega) (3 / 8) rotI).charpoly.roots = E₀ ::ₘ rest ∧
      rest.card + 1 = 3 ^ L ∧
      ∀ E ∈ rest, Real.log 20 / 432 < E - E₀ := by
  have hctr := d6_deg16_center_seed_and_tail (3 / 8) d0375Shift 20 27 d0375E6Eps 5 27 20
    (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    d0375E6Table1 d0375E6Table2 d0375E6Rays1 d0375E6Rays2
    d0375E6Lo1 d0375E6Lo1_16_lo d0375E6Lo1_16_hi d0375E6Cap1_16_0 d0375E6Cap1_16_1 d0375E6Cap1_16_2 d0375E6Cap1_16_3 d0375E6Cap1_16_4 d0375E6Utrial_ceil
    d0375E6Lo2 d0375E6Lo2_16_lo d0375E6Lo2_16_hi d0375E6Cap2_16_0 d0375E6Cap2_16_1 d0375E6Cap2_16_2 d0375E6Cap2_16_3 d0375E6Cap2_16_4 d0375E6RelTail
    d0375E6P0 d0375E6Q0
    d0375E6_rays1_exact d0375E6_rays2_exact d0375E6_pows16_exact.1 d0375E6_pows16_exact.2 d0375E6_initial_bounds_exact
    (by simpa using h1_I) (by simpa using h1_Z) (by simpa using h1_X) (by simpa using h1_R1) (by simpa using h1_R2)
    (by simpa using h2_I) (by simpa using h2_Z) (by simpa using h2_X) (by simpa using h2_R1) (by simpa using h2_R2)
    (by omega) ψ hψ_nz hψ_le
  have hgap := spin1_bootstrap_chain_charpoly_gap (n0 := 80) ⟨40, by omega⟩ (by omega) (b0 := 27) (by norm_num)
    d0375E6CenterChain.tail d0375E6_center_chain_exact (3 / 8) d0375Shift
    (by simpa [d0375E6P0] using hctr.1) (by simpa [d0375E6Q0] using hctr.2.1) hL_even
    (by rw [show 80 * 2 ^ d0375E6CenterChain.tail.length = 1280 by rfl]; exact hL_ge)
  rw [show (27 : ℝ) * (2 : ℝ) ^ d0375E6CenterChain.tail.length = 432 by
    rw [show d0375E6CenterChain.tail.length = 4 by rfl]; norm_num] at hgap
  exact hgap

theorem d0375e6_sharp_interval_3e6_gap_1280
    (h1_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.2.2 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.2.2 : ℝ)| ≤ (d0375E6Eps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 160)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (3 / 8) rotI).mulVec ψ) +
      (d0375Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - 3 / 8| ≤ (3 / 1000000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 1280 ≤ L) :
    let hH := H_spin1_isHermitian L (by omega) D rotI
    ∃ k₀ : Spin1Cfg L,
      (∀ k : Spin1Cfg L, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      (∀ k : Spin1Cfg L, k ≠ k₀ → Real.log 20 / 432 < hH.eigenvalues k - hH.eigenvalues k₀) := by
  have hctr := d6_deg16_center_seed_and_tail (3 / 8) d0375Shift 20 27 d0375E6Eps 5 27 20
    (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    d0375E6Table1 d0375E6Table2 d0375E6Rays1 d0375E6Rays2
    d0375E6Lo1 d0375E6Lo1_16_lo d0375E6Lo1_16_hi d0375E6Cap1_16_0 d0375E6Cap1_16_1 d0375E6Cap1_16_2 d0375E6Cap1_16_3 d0375E6Cap1_16_4 d0375E6Utrial_ceil
    d0375E6Lo2 d0375E6Lo2_16_lo d0375E6Lo2_16_hi d0375E6Cap2_16_0 d0375E6Cap2_16_1 d0375E6Cap2_16_2 d0375E6Cap2_16_3 d0375E6Cap2_16_4 d0375E6RelTail
    d0375E6P0 d0375E6Q0
    d0375E6_rays1_exact d0375E6_rays2_exact d0375E6_pows16_exact.1 d0375E6_pows16_exact.2 d0375E6_initial_bounds_exact
    (by simpa using h1_I) (by simpa using h1_Z) (by simpa using h1_X) (by simpa using h1_R1) (by simpa using h1_R2)
    (by simpa using h2_I) (by simpa using h2_Z) (by simpa using h2_X) (by simpa using h2_R1) (by simpa using h2_R2)
    (by omega) ψ hψ_nz hψ_le
  have hctr_S := hctr.1
  rw [show ((27 : ℚ) : ℝ) = (27 : ℝ) by norm_num] at hctr_S
  have hctr_tail := hctr.2.2
  rw [show ((27 : ℚ) : ℝ) = (27 : ℝ) by norm_num] at hctr_tail
  have hseed := spin1_sharpened_interval_seed (n0 := 80) ⟨40, by omega⟩ (by omega)
    27 d0375E6P0 d0375E6RelTail d0375E6SqrtWitness (((3 : ℚ) / 1000000))
    (((762911 : ℚ) / 10000000)) (((791237 : ℚ) / 5000000))
    d0375E6_sharp4_seed_exact (3 / 8) D d0375Shift (by push_cast; exact hD) hctr_S hctr_tail
  have hgap := spin1_bootstrap_chain_gap (n0 := 80) ⟨40, by omega⟩ (by omega) (b0 := 27) (by norm_num)
    d0375E6Sharp4Chain.tail d0375E6_sharp4_chain_exact D d0375Shift hseed.1 hseed.2 hL_even
    (by rw [show 80 * 2 ^ d0375E6Sharp4Chain.tail.length = 1280 by rfl]; exact hL_ge)
  rw [show (27 : ℝ) * (2 : ℝ) ^ d0375E6Sharp4Chain.tail.length = 432 by
    rw [show d0375E6Sharp4Chain.tail.length = 4 by rfl]; norm_num] at hgap
  exact hgap

theorem d0375e6_sharp_interval_3e6_charpoly_gap_1280
    (h1_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.2.2 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.2.2 : ℝ)| ≤ (d0375E6Eps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 160)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (3 / 8) rotI).mulVec ψ) +
      (d0375Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - 3 / 8| ≤ (3 / 1000000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 1280 ≤ L) :
    ∃ (E₀ : ℝ) (rest : Multiset ℝ),
      (H_spin1 L (by omega) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
      rest.card + 1 = 3 ^ L ∧
      ∀ E ∈ rest, Real.log 20 / 432 < E - E₀ := by
  have hctr := d6_deg16_center_seed_and_tail (3 / 8) d0375Shift 20 27 d0375E6Eps 5 27 20
    (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    d0375E6Table1 d0375E6Table2 d0375E6Rays1 d0375E6Rays2
    d0375E6Lo1 d0375E6Lo1_16_lo d0375E6Lo1_16_hi d0375E6Cap1_16_0 d0375E6Cap1_16_1 d0375E6Cap1_16_2 d0375E6Cap1_16_3 d0375E6Cap1_16_4 d0375E6Utrial_ceil
    d0375E6Lo2 d0375E6Lo2_16_lo d0375E6Lo2_16_hi d0375E6Cap2_16_0 d0375E6Cap2_16_1 d0375E6Cap2_16_2 d0375E6Cap2_16_3 d0375E6Cap2_16_4 d0375E6RelTail
    d0375E6P0 d0375E6Q0
    d0375E6_rays1_exact d0375E6_rays2_exact d0375E6_pows16_exact.1 d0375E6_pows16_exact.2 d0375E6_initial_bounds_exact
    (by simpa using h1_I) (by simpa using h1_Z) (by simpa using h1_X) (by simpa using h1_R1) (by simpa using h1_R2)
    (by simpa using h2_I) (by simpa using h2_Z) (by simpa using h2_X) (by simpa using h2_R1) (by simpa using h2_R2)
    (by omega) ψ hψ_nz hψ_le
  have hctr_S := hctr.1
  rw [show ((27 : ℚ) : ℝ) = (27 : ℝ) by norm_num] at hctr_S
  have hctr_tail := hctr.2.2
  rw [show ((27 : ℚ) : ℝ) = (27 : ℝ) by norm_num] at hctr_tail
  have hseed := spin1_sharpened_interval_seed (n0 := 80) ⟨40, by omega⟩ (by omega)
    27 d0375E6P0 d0375E6RelTail d0375E6SqrtWitness (((3 : ℚ) / 1000000))
    (((762911 : ℚ) / 10000000)) (((791237 : ℚ) / 5000000))
    d0375E6_sharp4_seed_exact (3 / 8) D d0375Shift (by push_cast; exact hD) hctr_S hctr_tail
  have hgap := spin1_bootstrap_chain_charpoly_gap (n0 := 80) ⟨40, by omega⟩ (by omega) (b0 := 27) (by norm_num)
    d0375E6Sharp4Chain.tail d0375E6_sharp4_chain_exact D d0375Shift hseed.1 hseed.2 hL_even
    (by rw [show 80 * 2 ^ d0375E6Sharp4Chain.tail.length = 1280 by rfl]; exact hL_ge)
  rw [show (27 : ℝ) * (2 : ℝ) ^ d0375E6Sharp4Chain.tail.length = 432 by
    rw [show d0375E6Sharp4Chain.tail.length = 4 by rfl]; norm_num] at hgap
  exact hgap

theorem d0375e6_sharp_interval_8e6_gap_2560
    (h1_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.2.2 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.2.2 : ℝ)| ≤ (d0375E6Eps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 160)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (3 / 8) rotI).mulVec ψ) +
      (d0375Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - 3 / 8| ≤ (1 / 125000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 2560 ≤ L) :
    let hH := H_spin1_isHermitian L (by omega) D rotI
    ∃ k₀ : Spin1Cfg L,
      (∀ k : Spin1Cfg L, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      (∀ k : Spin1Cfg L, k ≠ k₀ → Real.log 20 / 864 < hH.eigenvalues k - hH.eigenvalues k₀) := by
  have hctr := d6_deg16_center_seed_and_tail (3 / 8) d0375Shift 20 27 d0375E6Eps 5 27 20
    (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    d0375E6Table1 d0375E6Table2 d0375E6Rays1 d0375E6Rays2
    d0375E6Lo1 d0375E6Lo1_16_lo d0375E6Lo1_16_hi d0375E6Cap1_16_0 d0375E6Cap1_16_1 d0375E6Cap1_16_2 d0375E6Cap1_16_3 d0375E6Cap1_16_4 d0375E6Utrial_ceil
    d0375E6Lo2 d0375E6Lo2_16_lo d0375E6Lo2_16_hi d0375E6Cap2_16_0 d0375E6Cap2_16_1 d0375E6Cap2_16_2 d0375E6Cap2_16_3 d0375E6Cap2_16_4 d0375E6RelTail
    d0375E6P0 d0375E6Q0
    d0375E6_rays1_exact d0375E6_rays2_exact d0375E6_pows16_exact.1 d0375E6_pows16_exact.2 d0375E6_initial_bounds_exact
    (by simpa using h1_I) (by simpa using h1_Z) (by simpa using h1_X) (by simpa using h1_R1) (by simpa using h1_R2)
    (by simpa using h2_I) (by simpa using h2_Z) (by simpa using h2_X) (by simpa using h2_R1) (by simpa using h2_R2)
    (by omega) ψ hψ_nz hψ_le
  have hctr_S := hctr.1
  rw [show ((27 : ℚ) : ℝ) = (27 : ℝ) by norm_num] at hctr_S
  have hctr_tail := hctr.2.2
  rw [show ((27 : ℚ) : ℝ) = (27 : ℝ) by norm_num] at hctr_tail
  have hseed := spin1_sharpened_interval_seed (n0 := 80) ⟨40, by omega⟩ (by omega)
    27 d0375E6P0 d0375E6RelTail d0375E6SqrtWitness (((1 : ℚ) / 125000))
    (((19781 : ℚ) / 250000)) (((161273 : ℚ) / 1000000))
    d0375E6_sharp5_seed_exact (3 / 8) D d0375Shift (by push_cast; exact hD) hctr_S hctr_tail
  have hgap := spin1_bootstrap_chain_gap (n0 := 80) ⟨40, by omega⟩ (by omega) (b0 := 27) (by norm_num)
    d0375E6Sharp5Chain.tail d0375E6_sharp5_chain_exact D d0375Shift hseed.1 hseed.2 hL_even
    (by rw [show 80 * 2 ^ d0375E6Sharp5Chain.tail.length = 2560 by rfl]; exact hL_ge)
  rw [show (27 : ℝ) * (2 : ℝ) ^ d0375E6Sharp5Chain.tail.length = 864 by
    rw [show d0375E6Sharp5Chain.tail.length = 5 by rfl]; norm_num] at hgap
  exact hgap

theorem d0375e6_sharp_interval_8e6_charpoly_gap_2560
    (h1_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h1_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (20 : ℝ) - ((d6Raw5 d0375E6Table1 n).2.2.2.2 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_I  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotI   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_Z  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotZ   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_X  : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rotX   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_R1 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6   (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.2.1 : ℝ)| ≤ (d0375E6Eps : ℝ))
    (h2_R2 : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 16 → |Z_spin1 n (by omega) (3 / 8) d0375Shift rot6_2 (27 : ℝ) - ((d6Raw5 d0375E6Table2 n).2.2.2.2 : ℝ)| ≤ (d0375E6Eps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 160)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (3 / 8) rotI).mulVec ψ) +
      (d0375Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - 3 / 8| ≤ (1 / 125000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 2560 ≤ L) :
    ∃ (E₀ : ℝ) (rest : Multiset ℝ),
      (H_spin1 L (by omega) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
      rest.card + 1 = 3 ^ L ∧
      ∀ E ∈ rest, Real.log 20 / 864 < E - E₀ := by
  have hctr := d6_deg16_center_seed_and_tail (3 / 8) d0375Shift 20 27 d0375E6Eps 5 27 20
    (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num)
    d0375E6Table1 d0375E6Table2 d0375E6Rays1 d0375E6Rays2
    d0375E6Lo1 d0375E6Lo1_16_lo d0375E6Lo1_16_hi d0375E6Cap1_16_0 d0375E6Cap1_16_1 d0375E6Cap1_16_2 d0375E6Cap1_16_3 d0375E6Cap1_16_4 d0375E6Utrial_ceil
    d0375E6Lo2 d0375E6Lo2_16_lo d0375E6Lo2_16_hi d0375E6Cap2_16_0 d0375E6Cap2_16_1 d0375E6Cap2_16_2 d0375E6Cap2_16_3 d0375E6Cap2_16_4 d0375E6RelTail
    d0375E6P0 d0375E6Q0
    d0375E6_rays1_exact d0375E6_rays2_exact d0375E6_pows16_exact.1 d0375E6_pows16_exact.2 d0375E6_initial_bounds_exact
    (by simpa using h1_I) (by simpa using h1_Z) (by simpa using h1_X) (by simpa using h1_R1) (by simpa using h1_R2)
    (by simpa using h2_I) (by simpa using h2_Z) (by simpa using h2_X) (by simpa using h2_R1) (by simpa using h2_R2)
    (by omega) ψ hψ_nz hψ_le
  have hctr_S := hctr.1
  rw [show ((27 : ℚ) : ℝ) = (27 : ℝ) by norm_num] at hctr_S
  have hctr_tail := hctr.2.2
  rw [show ((27 : ℚ) : ℝ) = (27 : ℝ) by norm_num] at hctr_tail
  have hseed := spin1_sharpened_interval_seed (n0 := 80) ⟨40, by omega⟩ (by omega)
    27 d0375E6P0 d0375E6RelTail d0375E6SqrtWitness (((1 : ℚ) / 125000))
    (((19781 : ℚ) / 250000)) (((161273 : ℚ) / 1000000))
    d0375E6_sharp5_seed_exact (3 / 8) D d0375Shift (by push_cast; exact hD) hctr_S hctr_tail
  have hgap := spin1_bootstrap_chain_charpoly_gap (n0 := 80) ⟨40, by omega⟩ (by omega) (b0 := 27) (by norm_num)
    d0375E6Sharp5Chain.tail d0375E6_sharp5_chain_exact D d0375Shift hseed.1 hseed.2 hL_even
    (by rw [show 80 * 2 ^ d0375E6Sharp5Chain.tail.length = 2560 by rfl]; exact hL_ge)
  rw [show (27 : ℝ) * (2 : ℝ) ^ d0375E6Sharp5Chain.tail.length = 864 by
    rw [show d0375E6Sharp5Chain.tail.length = 5 by rfl]; norm_num] at hgap
  exact hgap

end HaldaneD6Transport.D0375D6Certificate
