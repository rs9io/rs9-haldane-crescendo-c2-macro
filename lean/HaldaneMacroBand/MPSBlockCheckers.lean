import HaldaneMacroBand.MPSCheckers
import Mathlib.Tactic

/-!
# Symmetry-Block Pure-Kernel `W`-Symmetric MPS Certificate Checker (`MPSBlockCheckers`)

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
Date: 2 December 2026

Zero-`native_decide`, zero-`sorry` symmetry-block decomposition engine for `W`-symmetric
(`A_1 W = W A_1ᵀ`, `A_0 W = -W A_2ᵀ`) periodic spin-1 MPS transfer operators with `U(1)`
conservation, ket-bra swap `Σ`, and exact spin-flip involution `G_S`:

1. General finite-bucket charge-block splitting (`quad_split_buckets`) and orthogonal signed
   involution splitting (`quad_split_signed_involution`).
2. Pure `χ × χ` integer geometry verifier (`checkWSymmGeom`) proving `S := simOfW w2 (T_mps A)`
   and `B_S := simOfW w2 (B_shifted_symm A D a)` are Hermitian, `U(1)`-block-diagonal,
   `Σ`-invariant, and `S` commutes with the exact signed permutations `G_S` and `J_S = Σ ∘ G_S`
   with zero square-root loss (`√(w2 p) √(w2 (G p)) = 2 u_{p.1} u_{p.2} ∈ ℤ`).
3. Unified exact-integer orbit-block checkers (`Raw`, `J`, `K4`) supporting both `O(d^2)`
   weighted positive-vector bounds and `O(d^3)` scaled-rounded `LDLᵀ + Gershgorin` bounds with
   optional rank-1 deflation.
4. One-call `WSymmBlockMPSCert` (`r_neg = 3`) discharging the full production `D = 0` OpenAI
   `χ = 26` variational energy shift `a = 700741/500000` for **all even `L ≥ 68`** directly on
   concrete `H_spin1 L hn D rotI`.
-/

namespace HaldaneMacroBand.MPSBlockCheckers

open scoped BigOperators Matrix Kronecker
open Matrix PurityBootstrap.Spin1Hamiltonian HaldaneMacroBand.Spin1MPS HaldaneMacroBand.MPSCheckers

/-! ## Section 1: Bucket Partitioning & Orthogonal Signed Involution Splitting -/

/-- Orthogonal splitting of `x ⬝ᵥ x` and `x ⬝ᵥ S *ᵥ x` across a finite bucket map `bucket : ι → Fin m`
whenever `S` is bucket-diagonal (`bucket p ≠ bucket q → S p q = 0`). -/
theorem quad_split_buckets {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (S : Matrix ι ι ℝ) (bucket : ι → Fin m)
    (hdiag : ∀ p q : ι, bucket p ≠ bucket q → S p q = 0) (x : ι → ℝ) :
    let proj : Fin m → (ι → ℝ) := fun b p => if bucket p = b then x p else 0
    dotProduct x x = ∑ b : Fin m, dotProduct (proj b) (proj b) ∧
    dotProduct x (S.mulVec x) = ∑ b : Fin m, dotProduct (proj b) (S.mulVec (proj b)) := by
  intro proj
  constructor
  · simp only [dotProduct, proj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (bucket p)]
    · simp
    · intro b _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, proj]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : bucket p = bucket q
    · rw [Finset.sum_eq_single (bucket p)]
      · simp [hpq]
      · intro b _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [hdiag p q hpq]
      simp only [zero_mul, mul_zero]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hpb : bucket p = b
      · have hqb : bucket q ≠ b := fun h => hpq (hpb.trans h.symm)
        simp [hqb]
      · simp [hpb]

/-- Inner product against a vector `v` supported on a single bucket `b₀`. -/
lemma dotProduct_supported_bucket {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (bucket : ι → Fin m) (b₀ : Fin m) (v x : ι → ℝ)
    (hsupp : ∀ p : ι, bucket p ≠ b₀ → v p = 0) :
    dotProduct v x = dotProduct v (fun p => if bucket p = b₀ then x p else 0) := by
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : bucket p = b₀
  · simp [hp]
  · simp [hp, hsupp p hp]

/-- Orthogonal splitting under any signed involution `(P, σ)` commuting with symmetric `S`:
`P (P p) = p`, `(σ p)^2 = 1`, `σ (P p) = σ p`, `S (P p) (P q) = σ p * σ q * S p q`. -/
theorem quad_split_signed_involution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : Sᵀ = S)
    (P : ι → ι) (σ : ι → ℝ)
    (hPP : ∀ p, P (P p) = p) (hσ2 : ∀ p, (σ p) ^ 2 = 1) (hσP : ∀ p, σ (P p) = σ p)
    (hSP : ∀ p q, S (P p) (P q) = σ p * σ q * S p q)
    (x : ι → ℝ) :
    let xp : ι → ℝ := fun p => (x p + σ p * x (P p)) / 2
    let xm : ι → ℝ := fun p => (x p - σ p * x (P p)) / 2
    (∀ p, xp (P p) = σ p * xp p) ∧
    (∀ p, xm (P p) = -(σ p * xm p)) ∧
    dotProduct x x = dotProduct xp xp + dotProduct xm xm ∧
    dotProduct x (S.mulVec x) = dotProduct xp (S.mulVec xp) + dotProduct xm (S.mulVec xm) := by
  intro xp xm
  have hxp_eig : ∀ p, xp (P p) = σ p * xp p := fun p => by
    dsimp only [xp]; rw [hPP p, hσP p]
    have h1 : σ p * σ p = 1 := by rw [← sq, hσ2 p]
    calc (x (P p) + σ p * x p) / 2
        = (σ p * σ p * x (P p) + σ p * x p) / 2 := by rw [h1, one_mul]
      _ = σ p * ((x p + σ p * x (P p)) / 2) := by ring
  have hxm_eig : ∀ p, xm (P p) = -(σ p * xm p) := fun p => by
    dsimp only [xm]; rw [hPP p, hσP p]
    have h1 : σ p * σ p = 1 := by rw [← sq, hσ2 p]
    calc (x (P p) - σ p * x p) / 2
        = (σ p * σ p * x (P p) - σ p * x p) / 2 := by rw [h1, one_mul]
      _ = -(σ p * ((x p - σ p * x (P p)) / 2)) := by ring
  have hsum_x : x = xp + xm := by funext p; simp only [Pi.add_apply, xp, xm]; ring
  let eP : ι ≃ ι := ⟨P, P, hPP, hPP⟩
  have hnorm_orth : dotProduct xp xm = 0 := by
    have hneg : dotProduct xp xm = -dotProduct xp xm := by
      calc dotProduct xp xm
          = ∑ p : ι, xp (P p) * xm (P p) := (Equiv.sum_comp eP (fun p => xp p * xm p)).symm
        _ = ∑ p : ι, (σ p * xp p) * (-(σ p * xm p)) :=
            Finset.sum_congr rfl fun p _ => by rw [hxp_eig p, hxm_eig p]
        _ = -∑ p : ι, xp p * xm p := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            have h1 : σ p * σ p = 1 := by rw [← sq, hσ2 p]
            linear_combination -(xp p * xm p) * h1
        _ = -dotProduct xp xm := rfl
    linarith
  have hS_orth : dotProduct xp (S.mulVec xm) = 0 := by
    have hneg : dotProduct xp (S.mulVec xm) = -dotProduct xp (S.mulVec xm) := by
      calc dotProduct xp (S.mulVec xm)
          = ∑ p : ι, ∑ q : ι, xp p * S p q * xm q := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
        _ = ∑ p : ι, ∑ q : ι, xp (P p) * S (P p) (P q) * xm (P q) := by
            rw [← Equiv.sum_comp eP (fun p => ∑ q : ι, xp p * S p q * xm q)]
            refine Finset.sum_congr rfl fun p _ => ?_
            exact (Equiv.sum_comp eP (fun q => xp (P p) * S (P p) q * xm q)).symm
        _ = ∑ p : ι, ∑ q : ι, (σ p * xp p) * (σ p * σ q * S p q) * (-(σ q * xm q)) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
              rw [hxp_eig p, hxm_eig q, hSP p q]
        _ = -∑ p : ι, ∑ q : ι, xp p * S p q * xm q := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun q _ => ?_
            have hp1 : σ p * σ p = 1 := by rw [← sq, hσ2 p]
            have hq1 : σ q * σ q = 1 := by rw [← sq, hσ2 q]
            linear_combination -(xp p * S p q * xm q * (σ q * σ q)) * hp1 - (xp p * S p q * xm q) * hq1
        _ = -dotProduct xp (S.mulVec xm) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    linarith
  have hS_orth2 : dotProduct xm (S.mulVec xp) = 0 := by
    have hsym : dotProduct xm (S.mulVec xp) = dotProduct xp (S.mulVec xm) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, dotProduct_comm]
    rw [hsym, hS_orth]
  refine ⟨hxp_eig, hxm_eig, ?_, ?_⟩
  · conv_lhs => rw [hsum_x]
    rw [dotProduct_add, add_dotProduct, add_dotProduct, hnorm_orth, dotProduct_comm xm xp, hnorm_orth]
    ring
  · conv_lhs => rw [hsum_x]
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hS_orth, hS_orth2]
    ring

/-- Inner product of a `(P, σ)`-eigenvector `v` against `x = xp + xm`. -/
lemma dotProduct_involution_eig {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → ι) (σ : ι → ℝ) (τ : ℝ)
    (hPP : ∀ p, P (P p) = p) (hσ2 : ∀ p, (σ p) ^ 2 = 1) (hσP : ∀ p, σ (P p) = σ p)
    (v x : ι → ℝ) (hv : ∀ p, v (P p) = τ * σ p * v p) :
    (τ = 1 → dotProduct v x = dotProduct v (fun p => (x p + σ p * x (P p)) / 2) ∧
              dotProduct v (fun p => (x p - σ p * x (P p)) / 2) = 0) ∧
    (τ = -1 → dotProduct v x = dotProduct v (fun p => (x p - σ p * x (P p)) / 2) ∧
               dotProduct v (fun p => (x p + σ p * x (P p)) / 2) = 0) := by
  let eP : ι ≃ ι := ⟨P, P, hPP, hPP⟩
  have hcomp : ∀ s : ℝ, dotProduct v (fun p => σ p * x (P p)) = τ * dotProduct v x := fun _ => by
    calc dotProduct v (fun p => σ p * x (P p))
        = ∑ p : ι, v (P p) * (σ (P p) * x (P (P p))) :=
          (Equiv.sum_comp eP (fun p => v p * (σ p * x (P p)))).symm
      _ = ∑ p : ι, τ * (v p * x p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hv p, hσP p, hPP p]
          have h1 : σ p * σ p = 1 := by rw [← sq, hσ2 p]
          linear_combination (τ * v p * x p) * h1
      _ = τ * dotProduct v x := by rw [← Finset.mul_sum]; rfl
  have hpm : ∀ c : ℝ, dotProduct v (fun p => (x p + c * (σ p * x (P p))) / 2) =
      ((1 + c * τ) / 2) * dotProduct v x := fun c => by
    have hlin : dotProduct v (fun p => (x p + c * (σ p * x (P p))) / 2) =
        (dotProduct v x + c * dotProduct v (fun p => σ p * x (P p))) / 2 := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hlin, hcomp 0]; ring
  constructor
  · intro hτ; subst hτ
    have hp := hpm 1; have hm := hpm (-1)
    have hpe : (fun p => (x p + 1 * (σ p * x (P p))) / 2) = (fun p => (x p + σ p * x (P p)) / 2) := by
      funext p; ring
    have hme : (fun p => (x p + -1 * (σ p * x (P p))) / 2) = (fun p => (x p - σ p * x (P p)) / 2) := by
      funext p; ring
    rw [hpe] at hp; rw [hme] at hm
    exact ⟨by linarith, by linarith⟩
  · intro hτ; subst hτ
    have hp := hpm 1; have hm := hpm (-1)
    have hpe : (fun p => (x p + 1 * (σ p * x (P p))) / 2) = (fun p => (x p + σ p * x (P p)) / 2) := by
      funext p; ring
    have hme : (fun p => (x p + -1 * (σ p * x (P p))) / 2) = (fun p => (x p - σ p * x (P p)) / 2) := by
      funext p; ring
    rw [hpe] at hp; rw [hme] at hm
    exact ⟨by linarith, by linarith⟩

/-- 7-way charge-difference bucket map on `dh = h_i - h_j` (`Δ = 2 * dh`). -/
def dhBucket (z : ℤ) : Fin 7 :=
  if z = 0 then 0
  else if z = 1 then 1
  else if z = -1 then 2
  else if z = 2 then 3
  else if z = -2 then 4
  else if 3 ≤ z then 5
  else 6

lemma dhBucket_neg_map (z : ℤ) :
    (dhBucket z = 2 → dhBucket (-z) = 1) ∧
    (dhBucket z = 4 → dhBucket (-z) = 3) ∧
    (dhBucket z = 6 → dhBucket (-z) = 5) := by
  unfold dhBucket
  refine ⟨?_, ?_, ?_⟩ <;> (split_ifs <;> omega)

/-! ## Section 2: Pure `χ × χ` Integer `W`-Symmetry, `U(1)`, and Spin-Flip Geometry -/

/-- Pure-integer geometry of a `W`-symmetric `U(1) × ⟨Σ, G_S⟩` spin-1 MPS tensor. -/
structure WSymmGeom where
  χ : ℕ
  A : Array (Array (Array ℤ))
  w_arr : Array ℤ
  u_arr : Array ℤ
  flip_arr : Array ℕ
  sgn_arr : Array ℤ
  h_arr : Array ℤ

/-- Integer power of 2 helper (`2^k : ℤ`). -/
@[inline] def pow2Int (k : ℕ) : ℤ := (2 : ℤ) ^ k

/-- Pure-kernel `O(χ^2)` verifier for `W`-symmetry, `U(1)` conservation, and spin-flip identities. -/
def checkWSymmGeom (g : WSymmGeom) : Bool :=
  let χ := g.χ
  let A0 := g.A.getD 0 #[]
  let A1 := g.A.getD 1 #[]
  let A2 := g.A.getD 2 #[]
  decide (0 < χ) &&
  -- 1. Single-index arrays `w, u, flip, sgn, h`
  allBelow χ (fun i =>
    let wi := get1 g.w_arr i
    let ui := get1 g.u_arr i
    let fi := getNat g.flip_arr i
    let si := get1 g.sgn_arr i
    let hi := get1 g.h_arr i
    let wfi := get1 g.w_arr fi
    decide (0 < wi) && decide (0 < ui) &&
    decide (fi < χ) && decide (getNat g.flip_arr fi == i) &&
    decide (si == 1 || si == -1) && decide (get1 g.sgn_arr fi == -si) &&
    decide (get1 g.h_arr fi == -(hi + 1)) && decide (-3 ≤ hi) &&
    decide (2 * ui * ui == wi * wfi) &&
    (if 0 ≤ hi then
       decide (wfi * pow2Int (Int.toNat (2 * hi + 1)) == wi)
     else
       decide (wi * pow2Int (Int.toNat (-(2 * hi + 1))) == wfi))) &&
  -- 2. Pairwise `W`-symmetry, `U(1)` charge conservation, and exact spin-flip relations on `A_0, A_1, A_2`
  allBelow χ fun i => allBelow χ fun j =>
    let wi := get1 g.w_arr i; let wj := get1 g.w_arr j
    let fi := getNat g.flip_arr i; let fj := getNat g.flip_arr j
    let hi := get1 g.h_arr i; let hj := get1 g.h_arr j
    let sij := -(get1 g.sgn_arr i * get1 g.sgn_arr fj)
    let dh := hi - hj
    let a0 := get2 A0 i j; let a1 := get2 A1 i j; let a2 := get2 A2 i j
    let f0 := get2 A0 fi fj; let f1 := get2 A1 fi fj; let f2 := get2 A2 fi fj
    decide (a1 * wj == wi * get2 A1 j i) &&
    decide (a0 * wj == -(wi * get2 A2 j i)) &&
    decide (a0 == 0 || hj == hi + 1) &&
    decide (a1 == 0 || hj == hi) &&
    decide (a2 == 0 || hj == hi - 1) &&
    (if 0 ≤ dh then
       let p2 := pow2Int (Int.toNat dh)
       decide (sij * p2 * f0 == a2) &&
       decide (sij * p2 * f1 == -a1) &&
       decide (sij * p2 * f2 == a0)
     else
       let p2 := pow2Int (Int.toNat (-dh))
       decide (sij * f0 == p2 * a2) &&
       decide (sij * f1 == -(p2 * a1)) &&
       decide (sij * f2 == p2 * a0))

/-- Bundled mathematical properties derived from `checkWSymmGeom g = true`. -/
structure WSymmGeomProps (g : WSymmGeom) where
  hχ_pos : 0 < g.χ
  w : Fin g.χ → ℝ
  u : Fin g.χ → ℝ
  flip : Fin g.χ → Fin g.χ
  sgn : Fin g.χ → ℝ
  h : Fin g.χ → ℤ
  hw_eq : ∀ i, w i = (get1 g.w_arr i.1 : ℝ)
  hu_eq : ∀ i, u i = (get1 g.u_arr i.1 : ℝ)
  hflip_eq : ∀ i, (flip i).1 = getNat g.flip_arr i.1
  hsgn_eq : ∀ i, sgn i = (get1 g.sgn_arr i.1 : ℝ)
  hh_eq : ∀ i, h i = get1 g.h_arr i.1
  hw_pos : ∀ i, 0 < w i
  hu_pos : ∀ i, 0 < u i
  hflip_inv : ∀ i, flip (flip i) = i
  hsgn_sq : ∀ i, (sgn i) ^ 2 = 1
  hsgn_flip : ∀ i, sgn (flip i) = -sgn i
  hh_flip : ∀ i, h (flip i) = -(h i + 1)
  hh_ge : ∀ i, -3 ≤ h i
  hu_sq : ∀ i, 2 * (u i) ^ 2 = w i * w (flip i)
  hw_zpow : ∀ i, w (flip i) * (2 : ℝ) ^ (2 * h i + 1) = w i
  hW_T : ∀ p q, T_mps (matAOfArr g.χ g.A) p q * (w q.1 * w q.2) =
      (w p.1 * w p.2) * T_mps (matAOfArr g.χ g.A) q p
  hW_B : ∀ D a p q, B_shifted_symm (matAOfArr g.χ g.A) D a p q * (w q.1 * w q.2) =
      (w p.1 * w p.2) * B_shifted_symm (matAOfArr g.χ g.A) D a q p
  hT_u1 : ∀ p q, h p.1 - h p.2 ≠ h q.1 - h q.2 → T_mps (matAOfArr g.χ g.A) p q = 0
  hB_u1 : ∀ D a p q, h p.1 - h p.2 ≠ h q.1 - h q.2 → B_shifted_symm (matAOfArr g.χ g.A) D a p q = 0
  hS_G : ∀ p q,
      simOfW (fun r => w r.1 * w r.2) (T_mps (matAOfArr g.χ g.A)) (flip p.1, flip p.2) (flip q.1, flip q.2) =
        (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) *
          simOfW (fun r => w r.1 * w r.2) (T_mps (matAOfArr g.χ g.A)) p q
  hB_G : ∀ D a p q,
      simOfW (fun r => w r.1 * w r.2) (B_shifted_symm (matAOfArr g.χ g.A) D a) (flip p.1, flip p.2) (flip q.1, flip q.2) =
        (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) *
          simOfW (fun r => w r.1 * w r.2) (B_shifted_symm (matAOfArr g.χ g.A) D a) p q

lemma zpow_two_of_int_check {x y : ℝ} {k : ℤ}
    (hpos : 0 ≤ k → x * (2 : ℝ) ^ (Int.toNat k) = y)
    (hneg : ¬(0 ≤ k) → y * (2 : ℝ) ^ (Int.toNat (-k)) = x) :
    x * (2 : ℝ) ^ k = y := by
  by_cases hk : 0 ≤ k
  · have h1 := hpos hk
    have hk_eq : k = (Int.toNat k : ℤ) := (Int.toNat_of_nonneg hk).symm
    conv_lhs => rw [hk_eq, zpow_natCast]
    exact h1
  · have h1 := hneg hk
    have hnk : 0 ≤ -k := by omega
    have hk_eq : k = -((Int.toNat (-k) : ℤ)) := by omega
    rw [hk_eq, _root_.zpow_neg, zpow_natCast, ← h1]
    have hne : (2 : ℝ) ^ Int.toNat (-k) ≠ 0 := by positivity
    field_simp [hne]

set_option maxHeartbeats 800000 in
/-- Soundness of `checkWSymmGeom`: derives all exact `W`, `U(1)`, `Σ`, and `G_S` symmetry laws
solely from the `O(χ^2)` integer table checks! -/
noncomputable def wSymmGeomProps_of_check {g : WSymmGeom} (hchk : checkWSymmGeom g = true) :
    WSymmGeomProps g := by
  unfold checkWSymmGeom at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hχ_pos, h1d⟩, h2d⟩
  have h1i : ∀ i : Fin g.χ,
      0 < get1 g.w_arr i.1 ∧ 0 < get1 g.u_arr i.1 ∧
      getNat g.flip_arr i.1 < g.χ ∧ getNat g.flip_arr (getNat g.flip_arr i.1) = i.1 ∧
      (get1 g.sgn_arr i.1 = 1 ∨ get1 g.sgn_arr i.1 = -1) ∧
      get1 g.sgn_arr (getNat g.flip_arr i.1) = -get1 g.sgn_arr i.1 ∧
      get1 g.h_arr (getNat g.flip_arr i.1) = -(get1 g.h_arr i.1 + 1) ∧
      -3 ≤ get1 g.h_arr i.1 ∧
      2 * get1 g.u_arr i.1 * get1 g.u_arr i.1 = get1 g.w_arr i.1 * get1 g.w_arr (getNat g.flip_arr i.1) ∧
      (if 0 ≤ get1 g.h_arr i.1 then
        get1 g.w_arr (getNat g.flip_arr i.1) * pow2Int (Int.toNat (2 * get1 g.h_arr i.1 + 1)) = get1 g.w_arr i.1
       else
        get1 g.w_arr i.1 * pow2Int (Int.toNat (-(2 * get1 g.h_arr i.1 + 1))) = get1 g.w_arr (getNat g.flip_arr i.1)) := by
    intro i
    have hi := allBelow_eq_true.mp h1d i
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
    rcases hi with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hw, hu⟩, hflt⟩, hfinv⟩, hsgn⟩, hsf⟩, hhf⟩, hh3⟩, hu2⟩, hw2⟩
    refine ⟨hw, hu, hflt, hfinv, hsgn, hsf, hhf, hh3, hu2, ?_⟩
    split_ifs at hw2 ⊢ <;> simpa only [decide_eq_true_eq, beq_iff_eq] using hw2
  let w : Fin g.χ → ℝ := fun i => (get1 g.w_arr i.1 : ℝ)
  let u : Fin g.χ → ℝ := fun i => (get1 g.u_arr i.1 : ℝ)
  let flip : Fin g.χ → Fin g.χ := fun i => ⟨getNat g.flip_arr i.1, (h1i i).2.2.1⟩
  let sgn : Fin g.χ → ℝ := fun i => (get1 g.sgn_arr i.1 : ℝ)
  let h : Fin g.χ → ℤ := fun i => get1 g.h_arr i.1
  have hw_pos : ∀ i, 0 < w i := fun i => Int.cast_pos.mpr (h1i i).1
  have hu_pos : ∀ i, 0 < u i := fun i => Int.cast_pos.mpr (h1i i).2.1
  have hflip_inv : ∀ i, flip (flip i) = i := fun i => Fin.ext (h1i i).2.2.2.1
  have hsgn_sq : ∀ i, (sgn i) ^ 2 = 1 := fun i => by
    rcases (h1i i).2.2.2.2.1 with h1 | h1 <;> simp [sgn, h1]
  have hsgn_flip : ∀ i, sgn (flip i) = -sgn i := fun i => by
    have := (h1i i).2.2.2.2.2.1; change (get1 g.sgn_arr (getNat g.flip_arr i.1) : ℝ) = -(get1 g.sgn_arr i.1 : ℝ)
    exact_mod_cast this
  have hh_flip : ∀ i, h (flip i) = -(h i + 1) := fun i => (h1i i).2.2.2.2.2.2.1
  have hh_ge : ∀ i, -3 ≤ h i := fun i => (h1i i).2.2.2.2.2.2.2.1
  have hu_sq : ∀ i, 2 * (u i) ^ 2 = w i * w (flip i) := fun i => by
    have h0 := (h1i i).2.2.2.2.2.2.2.2.1
    have hc : ((2 * get1 g.u_arr i.1 * get1 g.u_arr i.1 : ℤ) : ℝ) =
        ((get1 g.w_arr i.1 * get1 g.w_arr (getNat g.flip_arr i.1) : ℤ) : ℝ) := by exact_mod_cast h0
    simp only [Int.cast_mul, Int.cast_ofNat] at hc
    dsimp [u, w, flip]; rw [sq]; linarith
  have hw_zpow : ∀ i, w (flip i) * (2 : ℝ) ^ (2 * h i + 1) = w i := fun i => by
    have h0 := (h1i i).2.2.2.2.2.2.2.2.2
    refine zpow_two_of_int_check (k := 2 * h i + 1) ?_ ?_
    · intro hk
      have hhi : 0 ≤ get1 g.h_arr i.1 := by dsimp [h] at hk; omega
      simp only [hhi, ↓reduceIte] at h0
      have hc : ((get1 g.w_arr (getNat g.flip_arr i.1) * pow2Int (Int.toNat (2 * get1 g.h_arr i.1 + 1)) : ℤ) : ℝ) =
          (get1 g.w_arr i.1 : ℝ) := by exact_mod_cast h0
      simpa [w, flip, h, pow2Int] using hc
    · intro hk
      have hhi : ¬(0 ≤ get1 g.h_arr i.1) := by dsimp [h] at hk; omega
      simp only [hhi, ↓reduceIte] at h0
      have hc : ((get1 g.w_arr i.1 * pow2Int (Int.toNat (-(2 * get1 g.h_arr i.1 + 1))) : ℤ) : ℝ) =
          (get1 g.w_arr (getNat g.flip_arr i.1) : ℝ) := by exact_mod_cast h0
      simpa [w, flip, h, pow2Int] using hc
  let Am := matAOfArr g.χ g.A
  have h2ij : ∀ i j : Fin g.χ,
      Am 1 i j * w j = w i * Am 1 j i ∧
      Am 0 i j * w j = -(w i * Am 2 j i) ∧
      (Am 0 i j = 0 ∨ h j = h i + 1) ∧
      (Am 1 i j = 0 ∨ h j = h i) ∧
      (Am 2 i j = 0 ∨ h j = h i - 1) ∧
      (-(sgn i * sgn (flip j))) * Am 0 (flip i) (flip j) * (2 : ℝ) ^ (h i - h j) = Am 2 i j ∧
      (-(sgn i * sgn (flip j))) * Am 1 (flip i) (flip j) * (2 : ℝ) ^ (h i - h j) = -Am 1 i j ∧
      (-(sgn i * sgn (flip j))) * Am 2 (flip i) (flip j) * (2 : ℝ) ^ (h i - h j) = Am 0 i j := by
    intro i j
    have hij := allBelow_eq_true.mp (allBelow_eq_true.mp h2d i) j
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hij
    rcases hij with ⟨⟨⟨⟨⟨h1w, h02w⟩, hu0⟩, hu1⟩, hu2⟩, hflp⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hc : ((get2 (g.A.getD 1 #[]) i.1 j.1 * get1 g.w_arr j.1 : ℤ) : ℝ) =
          ((get1 g.w_arr i.1 * get2 (g.A.getD 1 #[]) j.1 i.1 : ℤ) : ℝ) := by exact_mod_cast h1w
      simpa [Am, matAOfArr, get3, w] using hc
    · have hc : ((get2 (g.A.getD 0 #[]) i.1 j.1 * get1 g.w_arr j.1 : ℤ) : ℝ) =
          ((-(get1 g.w_arr i.1 * get2 (g.A.getD 2 #[]) j.1 i.1) : ℤ) : ℝ) := by exact_mod_cast h02w
      simpa [Am, matAOfArr, get3, w] using hc
    · rcases hu0 with h0 | h0
      · left; change (get2 (g.A.getD 0 #[]) i.1 j.1 : ℝ) = 0; rw [h0, Int.cast_zero]
      · right; exact h0
    · rcases hu1 with h0 | h0
      · left; change (get2 (g.A.getD 1 #[]) i.1 j.1 : ℝ) = 0; rw [h0, Int.cast_zero]
      · right; exact h0
    · rcases hu2 with h0 | h0
      · left; change (get2 (g.A.getD 2 #[]) i.1 j.1 : ℝ) = 0; rw [h0, Int.cast_zero]
      · right; exact h0
    · refine zpow_two_of_int_check (k := h i - h j) ?_ ?_
      · intro hdh
        simp only [show 0 ≤ get1 g.h_arr i.1 - get1 g.h_arr j.1 from hdh, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hflp
        have hc : ((-(get1 g.sgn_arr i.1 * get1 g.sgn_arr (getNat g.flip_arr j.1)) *
            pow2Int (Int.toNat (get1 g.h_arr i.1 - get1 g.h_arr j.1)) *
            get2 (g.A.getD 0 #[]) (getNat g.flip_arr i.1) (getNat g.flip_arr j.1) : ℤ) : ℝ) =
            (get2 (g.A.getD 2 #[]) i.1 j.1 : ℝ) := by exact_mod_cast hflp.1.1
        simp only [Int.cast_mul, Int.cast_neg, pow2Int, Int.cast_pow, Int.cast_ofNat] at hc
        change (-(sgn i * sgn (flip j))) * Am 0 (flip i) (flip j) * (2 : ℝ) ^ Int.toNat (h i - h j) = Am 2 i j
        dsimp [sgn, flip, Am, matAOfArr, get3, h]; linarith
      · intro hdh
        simp only [show ¬(0 ≤ get1 g.h_arr i.1 - get1 g.h_arr j.1) from hdh, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hflp
        have hc : ((-(get1 g.sgn_arr i.1 * get1 g.sgn_arr (getNat g.flip_arr j.1)) *
            get2 (g.A.getD 0 #[]) (getNat g.flip_arr i.1) (getNat g.flip_arr j.1) : ℤ) : ℝ) =
            ((pow2Int (Int.toNat (-(get1 g.h_arr i.1 - get1 g.h_arr j.1))) *
              get2 (g.A.getD 2 #[]) i.1 j.1 : ℤ) : ℝ) := by exact_mod_cast hflp.1.1
        simp only [Int.cast_mul, Int.cast_neg, pow2Int, Int.cast_pow, Int.cast_ofNat] at hc
        dsimp [sgn, flip, Am, matAOfArr, get3, h]; linarith
    · refine zpow_two_of_int_check (k := h i - h j) ?_ ?_
      · intro hdh
        simp only [show 0 ≤ get1 g.h_arr i.1 - get1 g.h_arr j.1 from hdh, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hflp
        have hc : ((-(get1 g.sgn_arr i.1 * get1 g.sgn_arr (getNat g.flip_arr j.1)) *
            pow2Int (Int.toNat (get1 g.h_arr i.1 - get1 g.h_arr j.1)) *
            get2 (g.A.getD 1 #[]) (getNat g.flip_arr i.1) (getNat g.flip_arr j.1) : ℤ) : ℝ) =
            (-(get2 (g.A.getD 1 #[]) i.1 j.1) : ℝ) := by exact_mod_cast hflp.1.2
        simp only [Int.cast_mul, Int.cast_neg, pow2Int, Int.cast_pow, Int.cast_ofNat] at hc
        dsimp [sgn, flip, Am, matAOfArr, get3, h]; linarith
      · intro hdh
        simp only [show ¬(0 ≤ get1 g.h_arr i.1 - get1 g.h_arr j.1) from hdh, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hflp
        have hc : ((-(get1 g.sgn_arr i.1 * get1 g.sgn_arr (getNat g.flip_arr j.1)) *
            get2 (g.A.getD 1 #[]) (getNat g.flip_arr i.1) (getNat g.flip_arr j.1) : ℤ) : ℝ) =
            ((-(pow2Int (Int.toNat (-(get1 g.h_arr i.1 - get1 g.h_arr j.1))) *
              get2 (g.A.getD 1 #[]) i.1 j.1) : ℤ) : ℝ) := by exact_mod_cast hflp.1.2
        simp only [Int.cast_mul, Int.cast_neg, pow2Int, Int.cast_pow, Int.cast_ofNat] at hc
        dsimp [sgn, flip, Am, matAOfArr, get3, h]; linarith
    · refine zpow_two_of_int_check (k := h i - h j) ?_ ?_
      · intro hdh
        simp only [show 0 ≤ get1 g.h_arr i.1 - get1 g.h_arr j.1 from hdh, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hflp
        have hc : ((-(get1 g.sgn_arr i.1 * get1 g.sgn_arr (getNat g.flip_arr j.1)) *
            pow2Int (Int.toNat (get1 g.h_arr i.1 - get1 g.h_arr j.1)) *
            get2 (g.A.getD 2 #[]) (getNat g.flip_arr i.1) (getNat g.flip_arr j.1) : ℤ) : ℝ) =
            (get2 (g.A.getD 0 #[]) i.1 j.1 : ℝ) := by exact_mod_cast hflp.2
        simp only [Int.cast_mul, Int.cast_neg, pow2Int, Int.cast_pow, Int.cast_ofNat] at hc
        dsimp [sgn, flip, Am, matAOfArr, get3, h]; linarith
      · intro hdh
        simp only [show ¬(0 ≤ get1 g.h_arr i.1 - get1 g.h_arr j.1) from hdh, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hflp
        have hc : ((-(get1 g.sgn_arr i.1 * get1 g.sgn_arr (getNat g.flip_arr j.1)) *
            get2 (g.A.getD 2 #[]) (getNat g.flip_arr i.1) (getNat g.flip_arr j.1) : ℤ) : ℝ) =
            ((pow2Int (Int.toNat (-(get1 g.h_arr i.1 - get1 g.h_arr j.1))) *
              get2 (g.A.getD 0 #[]) i.1 j.1 : ℤ) : ℝ) := by exact_mod_cast hflp.2
        simp only [Int.cast_mul, Int.cast_neg, pow2Int, Int.cast_pow, Int.cast_ofNat] at hc
        dsimp [sgn, flip, Am, matAOfArr, get3, h]; linarith
  have hW_rel := wSymm_of_A_rel Am w (fun i j => (h2ij i j).1) (fun i j => (h2ij i j).2.1)
  -- `U(1)` conservation for `A s * A t` and Kronecker sums
  have hA_u1 : ∀ (s : Fin 3) (i j : Fin g.χ),
      Am s i j = 0 ∨ h j = h i + (if s = 0 then 1 else if s = 1 then 0 else -1) := by
    intro s i j; fin_cases s
    · simpa using (h2ij i j).2.2.1
    · simpa using (h2ij i j).2.2.2.1
    · simpa [sub_eq_add_neg] using (h2ij i j).2.2.2.2.1
  have hAA_u1 : ∀ (s t : Fin 3) (i j : Fin g.χ),
      (Am s * Am t) i j = 0 ∨
        h j = h i + (if s = 0 then 1 else if s = 1 then 0 else -1) +
                    (if t = 0 then 1 else if t = 1 then 0 else -1) := by
    intro s t i j
    by_cases hEq : h j = h i + (if s = 0 then 1 else if s = 1 then 0 else -1) +
                               (if t = 0 then 1 else if t = 1 then 0 else -1)
    · exact Or.inr hEq
    · left
      simp only [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases hA_u1 s i k with h1 | h1
      · rw [h1, zero_mul]
      · rcases hA_u1 t k j with h2 | h2
        · rw [h2, mul_zero]
        · exfalso; apply hEq; omega
  have hT_u1 : ∀ p q, h p.1 - h p.2 ≠ h q.1 - h q.2 → T_mps Am p q = 0 := by
    intro p q hne
    simp only [T_mps, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rcases hA_u1 s p.1 q.1 with h1 | h1
    · rw [h1, zero_mul]
    · rcases hA_u1 s p.2 q.2 with h2 | h2
      · rw [h2, mul_zero]
      · exfalso; apply hne; omega
  have hB_u1 : ∀ D a p q, h p.1 - h p.2 ≠ h q.1 - h q.2 → B_shifted_symm Am D a p q = 0 := by
    intro D a p q hne
    have hkron0 : ∀ s t u v : Fin 3,
        ((if s = 0 then (1 : ℤ) else if s = 1 then 0 else -1) +
         (if t = 0 then 1 else if t = 1 then 0 else -1)) =
        ((if u = 0 then 1 else if u = 1 then 0 else -1) +
         (if v = 0 then 1 else if v = 1 then 0 else -1)) →
        ((Am s * Am t) ⊗ₖ (Am u * Am v)) p q = 0 := by
      intro s t u v hbal
      simp only [Matrix.kroneckerMap_apply]
      rcases hAA_u1 s t p.1 q.1 with h1 | h1
      · rw [h1, zero_mul]
      · rcases hAA_u1 u v p.2 q.2 with h2 | h2
        · rw [h2, mul_zero]
        · exfalso; apply hne; omega
    rw [B_shifted_symm_eq_kron_sum]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hdiag0 : ∑ s : Fin 3, ∑ t : Fin 3,
        (m_sz s * m_sz t + D / 2 * (m_sz s ^ 2 + m_sz t ^ 2) + a) *
          ((Am s * Am t) ⊗ₖ (Am s * Am t)) p q = 0 :=
      Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => by rw [hkron0 s t s t rfl, mul_zero]
    rw [hdiag0, zero_add]
    rw [hkron0 0 1 1 0 (by decide), hkron0 1 0 0 1 (by decide),
      hkron0 1 2 2 1 (by decide), hkron0 2 1 1 2 (by decide),
      hkron0 0 2 1 1 (by decide), hkron0 1 1 0 2 (by decide),
      hkron0 1 1 2 0 (by decide), hkron0 2 0 1 1 (by decide)]
    ring
  -- `G_S`-invariance of `S := simOfW w2 (T_mps Am)`
  have hS_G : ∀ p q,
      simOfW (fun r => w r.1 * w r.2) (T_mps Am) (flip p.1, flip p.2) (flip q.1, flip q.2) =
        (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) *
          simOfW (fun r => w r.1 * w r.2) (T_mps Am) p q := by
    intro p q
    have hsqrt_w : ∀ r : Fin g.χ × Fin g.χ,
        Real.sqrt (w r.1 * w r.2) =
          (2 : ℝ) ^ (h r.1 + h r.2 + 1) * Real.sqrt (w (flip r.1) * w (flip r.2)) := fun r => by
      have hw2 : w r.1 * w r.2 =
          ((2 : ℝ) ^ (h r.1 + h r.2 + 1)) ^ 2 * (w (flip r.1) * w (flip r.2)) := by
        have h1 := hw_zpow r.1; have h2 := hw_zpow r.2
        have hp2 : ((2 : ℝ) ^ (h r.1 + h r.2 + 1)) ^ 2 = (2 : ℝ) ^ (2 * h r.1 + 1) * (2 : ℝ) ^ (2 * h r.2 + 1) := by
          rw [← zpow_add₀ (by norm_num), ← zpow_natCast, ← _root_.zpow_mul]
          congr 1; ring
        rw [hp2, ← h1, ← h2]; ring
      rw [hw2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hT_flip : T_mps Am (flip p.1, flip p.2) (flip q.1, flip q.2) *
        (2 : ℝ) ^ (h p.1 - h q.1 + (h p.2 - h q.2)) =
        (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) * T_mps Am p q := by
      have hp2_split : (2 : ℝ) ^ (h p.1 - h q.1 + (h p.2 - h q.2)) =
          (2 : ℝ) ^ (h p.1 - h q.1) * (2 : ℝ) ^ (h p.2 - h q.2) := zpow_add₀ (by norm_num) _ _
      have hsgn_prod : (-(sgn p.1 * sgn (flip q.1))) * (-(sgn p.2 * sgn (flip q.2))) =
          (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) := by
        rw [hsgn_flip q.1, hsgn_flip q.2]; ring
      have hterm : ∀ (s s' : Fin 3) (c : ℝ),
          (-(sgn p.1 * sgn (flip q.1))) * Am s (flip p.1) (flip q.1) * (2 : ℝ) ^ (h p.1 - h q.1) = c * Am s' p.1 q.1 →
          (-(sgn p.2 * sgn (flip q.2))) * Am s (flip p.2) (flip q.2) * (2 : ℝ) ^ (h p.2 - h q.2) = c * Am s' p.2 q.2 →
          c ^ 2 = 1 →
          (Am s (flip p.1) (flip q.1) * Am s (flip p.2) (flip q.2)) *
            ((2 : ℝ) ^ (h p.1 - h q.1) * (2 : ℝ) ^ (h p.2 - h q.2)) =
          (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) * (Am s' p.1 q.1 * Am s' p.2 q.2) := by
        intro s s' c h1 h2 hc2
        have hmul := congrArg₂ (· * ·) h1 h2
        have hss : (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) * ((sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2)) = 1 := by
          have hp1 := hsgn_sq p.1; have hp2 := hsgn_sq p.2
          have hq1 := hsgn_sq q.1; have hq2 := hsgn_sq q.2
          calc (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) * ((sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2))
              = (sgn p.1) ^ 2 * (sgn p.2) ^ 2 * (sgn q.1) ^ 2 * (sgn q.2) ^ 2 := by ring
            _ = 1 := by rw [hp1, hp2, hq1, hq2]; ring
        have hL : (-(sgn p.1 * sgn (flip q.1))) * Am s (flip p.1) (flip q.1) * (2 : ℝ) ^ (h p.1 - h q.1) *
            ((-(sgn p.2 * sgn (flip q.2))) * Am s (flip p.2) (flip q.2) * (2 : ℝ) ^ (h p.2 - h q.2)) =
            ((sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2)) *
              ((Am s (flip p.1) (flip q.1) * Am s (flip p.2) (flip q.2)) *
                ((2 : ℝ) ^ (h p.1 - h q.1) * (2 : ℝ) ^ (h p.2 - h q.2))) := by
          rw [← hsgn_prod]; ring
        have hR : c * Am s' p.1 q.1 * (c * Am s' p.2 q.2) = Am s' p.1 q.1 * Am s' p.2 q.2 := by
          calc c * Am s' p.1 q.1 * (c * Am s' p.2 q.2) = c ^ 2 * (Am s' p.1 q.1 * Am s' p.2 q.2) := by ring
            _ = Am s' p.1 q.1 * Am s' p.2 q.2 := by rw [hc2, one_mul]
        rw [hL, hR] at hmul
        have hmul2 := congrArg (fun z => ((sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2)) * z) hmul
        rw [← mul_assoc, hss, one_mul] at hmul2
        exact hmul2
      have ht0 := hterm 0 2 1 (by simpa using (h2ij p.1 q.1).2.2.2.2.2.1)
        (by simpa using (h2ij p.2 q.2).2.2.2.2.2.1) (by norm_num)
      have ht1 := hterm 1 1 (-1) (by simpa using (h2ij p.1 q.1).2.2.2.2.2.2.1)
        (by simpa using (h2ij p.2 q.2).2.2.2.2.2.2.1) (by norm_num)
      have ht2 := hterm 2 0 1 (by simpa using (h2ij p.1 q.1).2.2.2.2.2.2.2)
        (by simpa using (h2ij p.2 q.2).2.2.2.2.2.2.2) (by norm_num)
      simp only [T_mps, Matrix.sum_apply, Fin.sum_univ_three, Matrix.kroneckerMap_apply]
      rw [hp2_split, add_mul, add_mul, ht0, ht1, ht2]; ring
    simp only [simOfW, Matrix.of_apply]
    rw [hsqrt_w p, hsqrt_w q]
    have hsp_ne : Real.sqrt (w (flip p.1) * w (flip p.2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (hw_pos _) (hw_pos _))).ne'
    have hsq_ne : Real.sqrt (w (flip q.1) * w (flip q.2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (hw_pos _) (hw_pos _))).ne'
    have h2p_ne : (2 : ℝ) ^ (h p.1 + h p.2 + 1) ≠ 0 := by positivity
    have h2q_ne : (2 : ℝ) ^ (h q.1 + h q.2 + 1) ≠ 0 := by positivity
    have hexp : (2 : ℝ) ^ (h p.1 + h p.2 + 1) / (2 : ℝ) ^ (h q.1 + h q.2 + 1) =
        (2 : ℝ) ^ (h p.1 - h q.1 + (h p.2 - h q.2)) := by
      rw [← zpow_sub₀ (by norm_num)]; congr 1; ring
    have hcore : T_mps Am (flip p.1, flip p.2) (flip q.1, flip q.2) * (2 : ℝ) ^ (h p.1 + h p.2 + 1) =
        (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) * T_mps Am p q * (2 : ℝ) ^ (h q.1 + h q.2 + 1) := by
      calc T_mps Am (flip p.1, flip p.2) (flip q.1, flip q.2) * (2 : ℝ) ^ (h p.1 + h p.2 + 1)
          = (T_mps Am (flip p.1, flip p.2) (flip q.1, flip q.2) *
              ((2 : ℝ) ^ (h p.1 + h p.2 + 1) / (2 : ℝ) ^ (h q.1 + h q.2 + 1))) *
            (2 : ℝ) ^ (h q.1 + h q.2 + 1) := by field_simp [h2q_ne]
        _ = (T_mps Am (flip p.1, flip p.2) (flip q.1, flip q.2) *
              (2 : ℝ) ^ (h p.1 - h q.1 + (h p.2 - h q.2))) *
            (2 : ℝ) ^ (h q.1 + h q.2 + 1) := by rw [hexp]
        _ = (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) * T_mps Am p q * (2 : ℝ) ^ (h q.1 + h q.2 + 1) := by
            rw [hT_flip]
    field_simp [hsp_ne, h2p_ne, h2q_ne]
    linear_combination hcore
  -- `G_S`-invariance of `B_S := simOfW w2 (B_shifted_symm Am D a)` for all `D, a`!
  have hB_G : ∀ D a p q,
      simOfW (fun r => w r.1 * w r.2) (B_shifted_symm Am D a) (flip p.1, flip p.2) (flip q.1, flip q.2) =
        (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) *
          simOfW (fun r => w r.1 * w r.2) (B_shifted_symm Am D a) p q := by
    intro D a p q
    have hsqrt_w : ∀ r : Fin g.χ × Fin g.χ,
        Real.sqrt (w r.1 * w r.2) =
          (2 : ℝ) ^ (h r.1 + h r.2 + 1) * Real.sqrt (w (flip r.1) * w (flip r.2)) := fun r => by
      have hw2 : w r.1 * w r.2 =
          ((2 : ℝ) ^ (h r.1 + h r.2 + 1)) ^ 2 * (w (flip r.1) * w (flip r.2)) := by
        have h1 := hw_zpow r.1; have h2 := hw_zpow r.2
        have hp2 : ((2 : ℝ) ^ (h r.1 + h r.2 + 1)) ^ 2 = (2 : ℝ) ^ (2 * h r.1 + 1) * (2 : ℝ) ^ (2 * h r.2 + 1) := by
          rw [← zpow_add₀ (by norm_num), ← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
        rw [hp2, ← h1, ← h2]; ring
      rw [hw2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    let flipS : Fin 3 → Fin 3 := fun s => if s = 0 then 2 else if s = 1 then 1 else 0
    let cS : Fin 3 → ℝ := fun s => if s = 1 then -1 else 1
    have hA_flip : ∀ (s : Fin 3) (i j : Fin g.χ),
        (-(sgn i * sgn (flip j))) * Am s (flip i) (flip j) * (2 : ℝ) ^ (h i - h j) =
          cS s * Am (flipS s) i j := fun s i j => by
      fin_cases s
      · simpa [flipS, cS] using (h2ij i j).2.2.2.2.2.1
      · simpa [flipS, cS] using (h2ij i j).2.2.2.2.2.2.1
      · simpa [flipS, cS] using (h2ij i j).2.2.2.2.2.2.2
    let eFlip : Fin g.χ ≃ Fin g.χ := ⟨flip, flip, hflip_inv, hflip_inv⟩
    have hAA_flip : ∀ (s t : Fin 3) (i j : Fin g.χ),
        (-(sgn i * sgn (flip j))) * (Am s * Am t) (flip i) (flip j) * (2 : ℝ) ^ (h i - h j) =
          (cS s * cS t) * (Am (flipS s) * Am (flipS t)) i j := fun s t i j => by
      simp only [Matrix.mul_apply]
      rw [← Equiv.sum_comp eFlip (fun k => Am s (flip i) k * Am t k (flip j))]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 := hA_flip s i k
      have h2 := hA_flip t k j
      have hmul := congrArg₂ (· * ·) h1 h2
      have hp2 : (2 : ℝ) ^ (h i - h k) * (2 : ℝ) ^ (h k - h j) = (2 : ℝ) ^ (h i - h j) := by
        rw [← zpow_add₀ (by norm_num)]; congr 1; ring
      have hss : (-(sgn i * sgn (flip k))) * (-(sgn k * sgn (flip j))) = -(sgn i * sgn (flip j)) := by
        rw [hsgn_flip k]
        have hk2 : sgn k * sgn k = 1 := by rw [← sq, hsgn_sq k]
        linear_combination -(sgn i * sgn (flip j)) * hk2
      calc -(sgn i * sgn (flip j)) * (Am s (flip i) (flip k) * Am t (flip k) (flip j)) * (2 : ℝ) ^ (h i - h j)
          = ((-(sgn i * sgn (flip k))) * Am s (flip i) (flip k) * (2 : ℝ) ^ (h i - h k)) *
            ((-(sgn k * sgn (flip j))) * Am t (flip k) (flip j) * (2 : ℝ) ^ (h k - h j)) := by
              rw [← hss, ← hp2]; ring
        _ = (cS s * Am (flipS s) i k) * (cS t * Am (flipS t) k j) := hmul
        _ = cS s * cS t * (Am (flipS s) i k * Am (flipS t) k j) := by ring
    have hkron_flip : ∀ (s t u v : Fin 3), cS s * cS t * (cS u * cS v) = 1 →
        ((Am s * Am t) ⊗ₖ (Am u * Am v)) (flip p.1, flip p.2) (flip q.1, flip q.2) *
          (2 : ℝ) ^ (h p.1 - h q.1 + (h p.2 - h q.2)) =
        (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) *
          ((Am (flipS s) * Am (flipS t)) ⊗ₖ (Am (flipS u) * Am (flipS v))) p q := fun s t u v hc1 => by
      simp only [Matrix.kroneckerMap_apply]
      have h1 := hAA_flip s t p.1 q.1
      have h2 := hAA_flip u v p.2 q.2
      have hmul := congrArg₂ (· * ·) h1 h2
      have hp2 : (2 : ℝ) ^ (h p.1 - h q.1 + (h p.2 - h q.2)) =
          (2 : ℝ) ^ (h p.1 - h q.1) * (2 : ℝ) ^ (h p.2 - h q.2) := zpow_add₀ (by norm_num) _ _
      have hsgn_prod : (-(sgn p.1 * sgn (flip q.1))) * (-(sgn p.2 * sgn (flip q.2))) =
          (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) := by
        rw [hsgn_flip q.1, hsgn_flip q.2]; ring
      have hss : ((sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2)) * ((sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2)) = 1 := by
        have hp1 := hsgn_sq p.1; have hp2s := hsgn_sq p.2
        have hq1 := hsgn_sq q.1; have hq2 := hsgn_sq q.2
        calc _ = (sgn p.1) ^ 2 * (sgn p.2) ^ 2 * (sgn q.1) ^ 2 * (sgn q.2) ^ 2 := by ring
          _ = 1 := by rw [hp1, hp2s, hq1, hq2]; ring
      have hL : (-(sgn p.1 * sgn (flip q.1))) * (Am s * Am t) (flip p.1) (flip q.1) * (2 : ℝ) ^ (h p.1 - h q.1) *
          ((-(sgn p.2 * sgn (flip q.2))) * (Am u * Am v) (flip p.2) (flip q.2) * (2 : ℝ) ^ (h p.2 - h q.2)) =
          ((sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2)) *
            (((Am s * Am t) (flip p.1) (flip q.1) * (Am u * Am v) (flip p.2) (flip q.2)) *
              (2 : ℝ) ^ (h p.1 - h q.1 + (h p.2 - h q.2))) := by
        rw [hp2, ← hsgn_prod]; ring
      have hR : cS s * cS t * (Am (flipS s) * Am (flipS t)) p.1 q.1 *
          (cS u * cS v * (Am (flipS u) * Am (flipS v)) p.2 q.2) =
          (Am (flipS s) * Am (flipS t)) p.1 q.1 * (Am (flipS u) * Am (flipS v)) p.2 q.2 := by
        calc _ = (cS s * cS t * (cS u * cS v)) *
              ((Am (flipS s) * Am (flipS t)) p.1 q.1 * (Am (flipS u) * Am (flipS v)) p.2 q.2) := by ring
          _ = _ := by rw [hc1, one_mul]
      rw [hL, hR] at hmul
      have hmul2 := congrArg (fun z => ((sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2)) * z) hmul
      rwa [← mul_assoc, hss, one_mul] at hmul2
    have hB_flip : B_shifted_symm Am D a (flip p.1, flip p.2) (flip q.1, flip q.2) *
        (2 : ℝ) ^ (h p.1 - h q.1 + (h p.2 - h q.2)) =
        (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) * B_shifted_symm Am D a p q := by
      rw [B_shifted_symm_eq_kron_sum]
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hdiag : (∑ s : Fin 3, ∑ t : Fin 3,
          (m_sz s * m_sz t + D / 2 * (m_sz s ^ 2 + m_sz t ^ 2) + a) *
            ((Am s * Am t) ⊗ₖ (Am s * Am t)) (flip p.1, flip p.2) (flip q.1, flip q.2)) *
            (2 : ℝ) ^ (h p.1 - h q.1 + (h p.2 - h q.2)) =
          (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) *
          (∑ s : Fin 3, ∑ t : Fin 3,
            (m_sz s * m_sz t + D / 2 * (m_sz s ^ 2 + m_sz t ^ 2) + a) *
              ((Am s * Am t) ⊗ₖ (Am s * Am t)) p q) := by
        rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]
        have hcoef : ∀ s t : Fin 3,
            m_sz s * m_sz t + D / 2 * (m_sz s ^ 2 + m_sz t ^ 2) + a =
            m_sz (flipS s) * m_sz (flipS t) + D / 2 * (m_sz (flipS s) ^ 2 + m_sz (flipS t) ^ 2) + a := fun s t => by
          fin_cases s <;> fin_cases t <;> simp [flipS, m_sz]
        have hterm : ∀ s t : Fin 3,
            (m_sz s * m_sz t + D / 2 * (m_sz s ^ 2 + m_sz t ^ 2) + a) *
              ((Am s * Am t) ⊗ₖ (Am s * Am t)) (flip p.1, flip p.2) (flip q.1, flip q.2) *
              (2 : ℝ) ^ (h p.1 - h q.1 + (h p.2 - h q.2)) =
            (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) *
              ((m_sz (flipS s) * m_sz (flipS t) + D / 2 * (m_sz (flipS s) ^ 2 + m_sz (flipS t) ^ 2) + a) *
                ((Am (flipS s) * Am (flipS t)) ⊗ₖ (Am (flipS s) * Am (flipS t))) p q) := fun s t => by
          have hc1 : cS s * cS t * (cS s * cS t) = 1 := by fin_cases s <;> fin_cases t <;> simp [cS]
          rw [mul_assoc, hkron_flip s t s t hc1, hcoef s t]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        simp only [Fin.sum_univ_three, flipS, Fin.reduceEq, ↓reduceIte]
        ring
      have hk1 := hkron_flip 0 1 1 0 (by simp [cS])
      have hk2 := hkron_flip 1 0 0 1 (by simp [cS])
      have hk3 := hkron_flip 1 2 2 1 (by simp [cS])
      have hk4 := hkron_flip 2 1 1 2 (by simp [cS])
      have hk5 := hkron_flip 0 2 1 1 (by simp [cS])
      have hk6 := hkron_flip 1 1 0 2 (by simp [cS])
      have hk7 := hkron_flip 1 1 2 0 (by simp [cS])
      have hk8 := hkron_flip 2 0 1 1 (by simp [cS])
      simp only [flipS, Fin.reduceEq, ↓reduceIte] at hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8
      rw [add_mul, hdiag]
      conv_lhs =>
        arg 2
        simp only [add_mul]
        rw [hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8]
      ring
    simp only [simOfW, Matrix.of_apply]
    rw [hsqrt_w p, hsqrt_w q]
    have hsp_ne : Real.sqrt (w (flip p.1) * w (flip p.2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (hw_pos _) (hw_pos _))).ne'
    have hsq_ne : Real.sqrt (w (flip q.1) * w (flip q.2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (hw_pos _) (hw_pos _))).ne'
    have h2p_ne : (2 : ℝ) ^ (h p.1 + h p.2 + 1) ≠ 0 := by positivity
    have h2q_ne : (2 : ℝ) ^ (h q.1 + h q.2 + 1) ≠ 0 := by positivity
    have hexp : (2 : ℝ) ^ (h p.1 + h p.2 + 1) / (2 : ℝ) ^ (h q.1 + h q.2 + 1) =
        (2 : ℝ) ^ (h p.1 - h q.1 + (h p.2 - h q.2)) := by
      rw [← zpow_sub₀ (by norm_num)]; congr 1; ring
    have hcore : B_shifted_symm Am D a (flip p.1, flip p.2) (flip q.1, flip q.2) * (2 : ℝ) ^ (h p.1 + h p.2 + 1) =
        (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) * B_shifted_symm Am D a p q * (2 : ℝ) ^ (h q.1 + h q.2 + 1) := by
      calc B_shifted_symm Am D a (flip p.1, flip p.2) (flip q.1, flip q.2) * (2 : ℝ) ^ (h p.1 + h p.2 + 1)
          = (B_shifted_symm Am D a (flip p.1, flip p.2) (flip q.1, flip q.2) *
              ((2 : ℝ) ^ (h p.1 + h p.2 + 1) / (2 : ℝ) ^ (h q.1 + h q.2 + 1))) *
            (2 : ℝ) ^ (h q.1 + h q.2 + 1) := by field_simp [h2q_ne]
        _ = (B_shifted_symm Am D a (flip p.1, flip p.2) (flip q.1, flip q.2) *
              (2 : ℝ) ^ (h p.1 - h q.1 + (h p.2 - h q.2))) *
            (2 : ℝ) ^ (h q.1 + h q.2 + 1) := by rw [hexp]
        _ = (sgn p.1 * sgn p.2) * (sgn q.1 * sgn q.2) * B_shifted_symm Am D a p q * (2 : ℝ) ^ (h q.1 + h q.2 + 1) := by
            rw [hB_flip]
    field_simp [hsp_ne, hsq_ne, h2p_ne, h2q_ne]
    linear_combination hcore
  exact ⟨hχ_pos, w, u, flip, sgn, h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    hw_pos, hu_pos, hflip_inv, hsgn_sq, hsgn_flip, hh_flip, hh_ge, hu_sq, hw_zpow,
    hW_rel.1, hW_rel.2, hT_u1, hB_u1, hS_G, hB_G⟩

/-- Ket-bra swap invariance of `T_mps A` and `B_shifted_symm A D a` (holds for ALL `A, D, a`!). -/
lemma T_and_B_sigma_inv {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ) (D a : ℝ)
    (p q : Fin χ × Fin χ) :
    T_mps A (p.2, p.1) (q.2, q.1) = T_mps A p q ∧
    B_shifted_symm A D a (p.2, p.1) (q.2, q.1) = B_shifted_symm A D a p q := by
  constructor
  · simp only [T_mps, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  · rw [B_shifted_symm_eq_kron_sum]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    have hdiag : ∀ s t : Fin 3, (A s * A t) p.2 q.2 * (A s * A t) p.1 q.1 =
        (A s * A t) p.1 q.1 * (A s * A t) p.2 q.2 := fun s t => mul_comm _ _
    simp_rw [hdiag]
    ring

/-! ## Section 3: Unified Orbit-Block Checkers (`Raw`, `J`, `K4`) & Deflated `LDLᵀ` Engine -/

/-- Exact integer `T_mps A` entry at `(pa, pb)` (zero-guarded for 94%-sparse `A_s`). -/
@[inline] def tEntryInt (A : Array (Array (Array ℤ))) (pa pb : ℕ × ℕ) : ℤ :=
  let a0 := get3 A 0 pa.1 pb.1
  let a1 := get3 A 1 pa.1 pb.1
  let a2 := get3 A 2 pa.1 pb.1
  (if a0 == 0 then 0 else a0 * get3 A 0 pa.2 pb.2) +
  (if a1 == 0 then 0 else a1 * get3 A 1 pa.2 pb.2) +
  (if a2 == 0 then 0 else a2 * get3 A 2 pa.2 pb.2)

lemma tEntryInt_cast_real (A : Array (Array (Array ℤ))) (pa pb : ℕ × ℕ) :
    (tEntryInt A pa pb : ℝ) =
      (get3 A 0 pa.1 pb.1 : ℝ) * (get3 A 0 pa.2 pb.2 : ℝ) +
      (get3 A 1 pa.1 pb.1 : ℝ) * (get3 A 1 pa.2 pb.2 : ℝ) +
      (get3 A 2 pa.1 pb.1 : ℝ) * (get3 A 2 pa.2 pb.2 : ℝ) := by
  unfold tEntryInt
  simp only [Int.cast_add]
  have hmul : ∀ x y : ℤ, ((if x == 0 then 0 else x * y : ℤ) : ℝ) = (x : ℝ) * (y : ℝ) := fun x y => by
    by_cases hx : x = 0
    · simp [hx]
    · have hbf : (x == 0) = false := beq_false_of_ne hx
      simp [hbf]
  rw [hmul, hmul, hmul]

/-- Pure-integer scaled-rounded `LDLᵀ + Gershgorin` checker for a general `W`-weighted block
with optional rank-1 deflation (`hasDefl = true` uses `v_blk`, `μ_num / μ_den`, `N_blk`). -/
def checkBlockCholPair (d : ℕ) (wFn : ℕ → ℤ) (mFn : ℕ → ℕ → ℤ)
    (hasDefl : Bool) (v_blk : Array ℤ) (μ_num μ_den : ℤ)
    (q_num q_den sc_p_num sc_p_den sc_m_num sc_m_den : ℤ)
    (L_p L_m : Array (Array ℤ)) : Bool :=
  forceInt (if hasDefl then sumIntBelow d (fun a => let v := get1 v_blk a; wFn a * v * v) else 1) fun N_blk =>
  let μd : ℤ := if hasDefl then μ_den else 1
  forceInt (sc_p_den * q_den * μd * N_blk) fun denP =>
  forceInt (sc_m_den * q_den * μd * N_blk) fun denM =>
  let aPlus := fun (a b : ℕ) =>
    let base := ((if a == b then q_num * wFn a else 0) - q_den * mFn a b) * μd * N_blk
    let rank1 := if hasDefl then q_den * μ_num * (wFn a * get1 v_blk a) * (wFn b * get1 v_blk b) else 0
    roundDiv (sc_p_num * (base + rank1)) denP
  let aMinus := fun (a b : ℕ) =>
    let base := ((if a == b then q_num * wFn a else 0) + q_den * mFn a b) * μd * N_blk
    let rank1 := if hasDefl then -(q_den * μ_num * (wFn a * get1 v_blk a) * (wFn b * get1 v_blk b)) else 0
    roundDiv (sc_m_num * (base + rank1)) denM
  decide (0 < q_den) && decide (0 < μd) && decide (0 < N_blk) &&
  decide (0 < sc_p_num) && decide (0 < sc_p_den) &&
  decide (0 < sc_m_num) && decide (0 < sc_m_den) &&
  checkCholFn d aPlus L_p (d : ℤ) &&
  checkCholFn d aMinus L_m (d : ℤ)

/-- **Soundness of `checkBlockCholPair`**: proves the two-sided deflated `W`-weighted block bound
`|yᵀ M y - (if hasDefl then μ (∑ W_a v_a y_a)^2 / N_blk else 0)| ≤ q ∑ W_a y_a^2`! -/
theorem quad_le_of_checkBlockCholPair {d : ℕ} {wFn : ℕ → ℤ} {mFn : ℕ → ℕ → ℤ}
    {hasDefl : Bool} {v_blk : Array ℤ} {μ_num μ_den q_num q_den sc_p_num sc_p_den sc_m_num sc_m_den : ℤ}
    {L_p L_m : Array (Array ℤ)}
    (hchk : checkBlockCholPair d wFn mFn hasDefl v_blk μ_num μ_den q_num q_den
      sc_p_num sc_p_den sc_m_num sc_m_den L_p L_m = true)
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : Mᵀ = M) (hMeq : ∀ a b : Fin d, M a b = (mFn a.1 b.1 : ℝ))
    (y : Fin d → ℝ) :
    let N_r : ℝ := ∑ a : Fin d, (wFn a.1 : ℝ) * (get1 v_blk a.1 : ℝ) ^ 2
    |dotProduct y (M.mulVec y) -
      (if hasDefl then ((μ_num : ℝ) / (μ_den : ℝ)) *
        (∑ a : Fin d, (wFn a.1 : ℝ) * (get1 v_blk a.1 : ℝ) * y a) ^ 2 / N_r else 0)| ≤
      ((q_num : ℝ) / (q_den : ℝ)) * ∑ a : Fin d, (wFn a.1 : ℝ) * (y a) ^ 2 := by
  unfold checkBlockCholPair at hchk
  simp only [forceInt_eq, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hqd, hμd⟩, hN⟩, hspn⟩, hspd⟩, hsmn⟩, hsmd⟩, hcholP⟩, hcholM⟩
  set N_blk : ℤ := if hasDefl then sumIntBelow d (fun a => let v := get1 v_blk a; wFn a * v * v) else 1
  set μd : ℤ := if hasDefl then μ_den else 1
  have hqd_r : (0 : ℝ) < (q_den : ℝ) := by exact_mod_cast hqd
  have hμd_r : (0 : ℝ) < (μd : ℝ) := by exact_mod_cast hμd
  have hN_r : (0 : ℝ) < (N_blk : ℝ) := by exact_mod_cast hN
  have hspn_r : (0 : ℝ) < (sc_p_num : ℝ) := by exact_mod_cast hspn
  have hspd_r : (0 : ℝ) < (sc_p_den : ℝ) := by exact_mod_cast hspd
  have hsmn_r : (0 : ℝ) < (sc_m_num : ℝ) := by exact_mod_cast hsmn
  have hsmd_r : (0 : ℝ) < (sc_m_den : ℝ) := by exact_mod_cast hsmd
  have hdenP_pos : (0 : ℤ) < sc_p_den * q_den * μd * N_blk := by positivity
  have hdenM_pos : (0 : ℤ) < sc_m_den * q_den * μd * N_blk := by positivity
  let q_r : ℝ := (q_num : ℝ) / (q_den : ℝ)
  let coef_r : ℝ := if hasDefl then (μ_num : ℝ) / ((μd : ℝ) * (N_blk : ℝ)) else 0
  let u_r : Fin d → ℝ := fun a => (wFn a.1 : ℝ) * (get1 v_blk a.1 : ℝ)
  let Mp : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b =>
    (if a = b then q_r * (wFn a.1 : ℝ) else 0) - M a b + coef_r * (u_r a * u_r b)
  let Mm : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b =>
    (if a = b then q_r * (wFn a.1 : ℝ) else 0) + M a b - coef_r * (u_r a * u_r b)
  have hMp_symm : Mpᵀ = Mp := by
    ext a b; simp only [Mp, Matrix.transpose_apply, Matrix.of_apply]
    have hMab : M b a = M a b := by have := congrFun (congrFun hM a) b; simpa using this
    by_cases h : a = b
    · subst h; simp
    · simp only [h, Ne.symm h, ↓reduceIte, hMab]; ring
  have hMm_symm : Mmᵀ = Mm := by
    ext a b; simp only [Mm, Matrix.transpose_apply, Matrix.of_apply]
    have hMab : M b a = M a b := by have := congrFun (congrFun hM a) b; simpa using this
    by_cases h : a = b
    · subst h; simp
    · simp only [h, Ne.symm h, ↓reduceIte, hMab]; ring
  have hMp_psd : 0 ≤ dotProduct y (Mp.mulVec y) := by
    refine psd_of_checkCholFn hcholP Mp hMp_symm
      (scale := (sc_p_num : ℝ) / (sc_p_den : ℝ)) (err := 1)
      (div_pos hspn_r hspd_r) (by norm_num) ?_ (by simp) y
    intro a b
    have hfeq : ((sc_p_num : ℝ) / (sc_p_den : ℝ)) * Mp a b =
        (((sc_p_num * (((if a.1 == b.1 then q_num * wFn a.1 else 0) - q_den * mFn a.1 b.1) * μd * N_blk +
          if hasDefl then q_den * μ_num * (wFn a.1 * get1 v_blk a.1) * (wFn b.1 * get1 v_blk b.1) else 0) : ℤ) : ℝ) /
          ((sc_p_den * q_den * μd * N_blk : ℤ) : ℝ)) := by
      simp only [Mp, Matrix.of_apply, hMeq, q_r, coef_r, u_r]
      by_cases hab : a = b
      · subst hab; cases hasDefl <;> simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        · simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_zero]
          field_simp [hspd_r.ne', hqd_r.ne', hμd_r.ne', hN_r.ne']; ring
        · simp only [Int.cast_mul, Int.cast_sub, Int.cast_add]
          field_simp [hspd_r.ne', hqd_r.ne', hμd_r.ne', hN_r.ne']
      · have hne : a.1 ≠ b.1 := fun heq => hab (Fin.ext heq)
        have hbf : (a.1 == b.1) = false := beq_false_of_ne hne
        cases hasDefl <;> simp only [hab, hbf, ↓reduceIte, Bool.false_eq_true]
        · simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_zero]
          field_simp [hspd_r.ne', hqd_r.ne', hμd_r.ne', hN_r.ne']; ring
        · simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_zero]
          field_simp [hspd_r.ne', hqd_r.ne', hμd_r.ne', hN_r.ne']; ring
    rw [hfeq]; exact abs_sub_roundDiv_le_one hdenP_pos
  have hMm_psd : 0 ≤ dotProduct y (Mm.mulVec y) := by
    refine psd_of_checkCholFn hcholM Mm hMm_symm
      (scale := (sc_m_num : ℝ) / (sc_m_den : ℝ)) (err := 1)
      (div_pos hsmn_r hsmd_r) (by norm_num) ?_ (by simp) y
    intro a b
    have hfeq : ((sc_m_num : ℝ) / (sc_m_den : ℝ)) * Mm a b =
        (((sc_m_num * (((if a.1 == b.1 then q_num * wFn a.1 else 0) + q_den * mFn a.1 b.1) * μd * N_blk +
          if hasDefl then -(q_den * μ_num * (wFn a.1 * get1 v_blk a.1) * (wFn b.1 * get1 v_blk b.1)) else 0) : ℤ) : ℝ) /
          ((sc_m_den * q_den * μd * N_blk : ℤ) : ℝ)) := by
      simp only [Mm, Matrix.of_apply, hMeq, q_r, coef_r, u_r]
      by_cases hab : a = b
      · subst hab; cases hasDefl <;> simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        · simp only [Int.cast_mul, Int.cast_add, Int.cast_zero]
          field_simp [hsmd_r.ne', hqd_r.ne', hμd_r.ne', hN_r.ne']; ring
        · simp only [Int.cast_mul, Int.cast_add, Int.cast_neg]
          field_simp [hsmd_r.ne', hqd_r.ne', hμd_r.ne', hN_r.ne']; ring
      · have hne : a.1 ≠ b.1 := fun heq => hab (Fin.ext heq)
        have hbf : (a.1 == b.1) = false := beq_false_of_ne hne
        cases hasDefl <;> simp only [hab, hbf, ↓reduceIte, Bool.false_eq_true]
        · simp only [Int.cast_mul, Int.cast_add, Int.cast_zero]
          field_simp [hsmd_r.ne', hqd_r.ne', hμd_r.ne', hN_r.ne']; ring
        · simp only [Int.cast_mul, Int.cast_add, Int.cast_neg, Int.cast_zero]
          field_simp [hsmd_r.ne', hqd_r.ne', hμd_r.ne', hN_r.ne']; ring
    rw [hfeq]; exact abs_sub_roundDiv_le_one hdenM_pos
  have hdiag : ∑ a : Fin d, ∑ b : Fin d, y a * ((if a = b then q_r * (wFn a.1 : ℝ) else 0) * y b) =
      q_r * ∑ a : Fin d, (wFn a.1 : ℝ) * (y a) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp; ring
    · intro b _ hba; simp [hba.symm]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  have hrank1 : ∑ a : Fin d, ∑ b : Fin d, y a * (coef_r * (u_r a * u_r b) * y b) =
      coef_r * (∑ a : Fin d, u_r a * y a) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hMp_exp : dotProduct y (Mp.mulVec y) =
      q_r * (∑ a : Fin d, (wFn a.1 : ℝ) * (y a) ^ 2) - dotProduct y (M.mulVec y) +
        coef_r * (∑ a : Fin d, u_r a * y a) ^ 2 := by
    rw [← hdiag, ← hrank1]
    simp only [dotProduct, Matrix.mulVec, Mp, Matrix.of_apply]
    conv_lhs => simp only [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hMm_exp : dotProduct y (Mm.mulVec y) =
      q_r * (∑ a : Fin d, (wFn a.1 : ℝ) * (y a) ^ 2) + dotProduct y (M.mulVec y) -
        coef_r * (∑ a : Fin d, u_r a * y a) ^ 2 := by
    rw [← hdiag, ← hrank1]
    simp only [dotProduct, Matrix.mulVec, Mm, Matrix.of_apply]
    conv_lhs => simp only [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hdefl_eq : coef_r * (∑ a : Fin d, u_r a * y a) ^ 2 =
      (if hasDefl then ((μ_num : ℝ) / (μ_den : ℝ)) *
        (∑ a : Fin d, (wFn a.1 : ℝ) * (get1 v_blk a.1 : ℝ) * y a) ^ 2 /
          (∑ a : Fin d, (wFn a.1 : ℝ) * (get1 v_blk a.1 : ℝ) ^ 2) else 0) := by
    cases hasDefl
    · simp [coef_r]
    · simp only [↓reduceIte, coef_r, u_r, N_blk, μd]
      have hN_cast : ((sumIntBelow d (fun a => let v := get1 v_blk a; wFn a * v * v) : ℤ) : ℝ) =
          ∑ a : Fin d, (wFn a.1 : ℝ) * (get1 v_blk a.1 : ℝ) ^ 2 := by
        rw [sumIntBelow_cast_real]
        refine Finset.sum_congr rfl fun a _ => by push_cast; ring
      rw [hN_cast]; ring
  dsimp only
  rw [← hdefl_eq, abs_le]
  constructor <;> linarith

/-! ### Orbit-Block Definitions & Coverage Checkers (`Raw`, `J`, `K4`) -/

/-- Accessor for representative pairs `(i, j)` stored as `Array (ℕ × ℕ)`. -/
@[inline] def getRep (reps : Array (ℕ × ℕ)) (a : ℕ) : ℕ × ℕ := reps.getD a (0, 0)

/-- Sign `σ(p) = sgn(p.1) * sgn(p.2) ∈ {±1}`. -/
@[inline] def pairSgnInt (g : WSymmGeom) (p : ℕ × ℕ) : ℤ :=
  get1 g.sgn_arr p.1 * get1 g.sgn_arr p.2

/-- Swap `Σ(i, j) = (j, i)`. -/
@[inline] def sigPair (p : ℕ × ℕ) : ℕ × ℕ := (p.2, p.1)

/-- Spin-flip `G(i, j) = (flip i, flip j)`. -/
@[inline] def gPair (g : WSymmGeom) (p : ℕ × ℕ) : ℕ × ℕ :=
  (getNat g.flip_arr p.1, getNat g.flip_arr p.2)

/-- Combined involution `J(i, j) = (flip j, flip i)`. -/
@[inline] def jPair (g : WSymmGeom) (p : ℕ × ℕ) : ℕ × ℕ :=
  (getNat g.flip_arr p.2, getNat g.flip_arr p.1)

/-- Canonical `J`-orbit list of `(q, sign_in_eigenspace, is_flipped)` for `p` at eigenvalue `τ ∈ {±1}`. -/
def jOrbitList (g : WSymmGeom) (τ : ℤ) (p : ℕ × ℕ) : List ((ℕ × ℕ) × ℤ × Bool) :=
  if jPair g p == p then [(p, 1, false)]
  else [(p, 1, false), (jPair g p, τ * pairSgnInt g p, true)]

/-- Canonical 4-branch `K4`-orbit list for `p` at eigenvalues `(τS, τG) ∈ {±1}^2`. -/
def k4OrbitList (g : WSymmGeom) (τS τG : ℤ) (p : ℕ × ℕ) : List ((ℕ × ℕ) × ℤ × Bool) :=
  let sp := sigPair p
  let gp := gPair g p
  let jp := jPair g p
  let sg := pairSgnInt g p
  [(p, 1, false)] ++
  (if sp != p then [(sp, τS, false)] else []) ++
  (if gp != p && gp != sp then [(gp, τG * sg, true)] else []) ++
  (if jp != p && jp != sp && jp != gp then [(jp, τS * τG * sg, true)] else [])

/-- Sum of `sgn * T(pa, qb) * (if isFlp then 2 u_1 u_2 else w_1 w_2)` over an orbit list of `pb` (zero-guarded). -/
def sumOrbMatEntry (g : WSymmGeom) (pa pb : ℕ × ℕ) (orb : List ((ℕ × ℕ) × ℤ × Bool)) : ℤ :=
  let wSame := get1 g.w_arr pb.1 * get1 g.w_arr pb.2
  let wFlip := 2 * get1 g.u_arr pb.1 * get1 g.u_arr pb.2
  orb.foldl (fun acc e =>
    acc + (let t := tEntryInt g.A pa e.1
           if t == 0 then 0 else e.2.1 * t * (if e.2.2 then wFlip else wSame))) 0

/-- Exact integer `W_b` and `M_b` from an orbit-list generator `orbFn : ℕ × ℕ → List (...)`. -/
@[inline] def orbW (g : WSymmGeom) (orbFn : ℕ × ℕ → List ((ℕ × ℕ) × ℤ × Bool))
    (reps : Array (ℕ × ℕ)) (a : ℕ) : ℤ :=
  let pa := getRep reps a
  ((orbFn pa).length : ℤ) * get1 g.w_arr pa.1 * get1 g.w_arr pa.2

@[inline] def orbM (g : WSymmGeom) (orbFn : ℕ × ℕ → List ((ℕ × ℕ) × ℤ × Bool))
    (reps : Array (ℕ × ℕ)) (a b : ℕ) : ℤ :=
  let pa := getRep reps a
  let pb := getRep reps b
  ((orbFn pa).length : ℤ) * sumOrbMatEntry g pa pb (orbFn pb)

/-- Check that `reps` covers every point `p` satisfying `pred p` with pairwise disjoint orbits `orbFn`. -/
def checkOrbitCoverage (χ : ℕ) (pred : ℕ × ℕ → Bool)
    (orbFn : ℕ × ℕ → List ((ℕ × ℕ) × ℤ × Bool)) (reps : Array (ℕ × ℕ)) : Bool :=
  let d := reps.size
  -- 1. Every rep is in bounds and satisfies `pred`, and all orbit elements are in bounds
  allBelow d (fun a =>
    let pa := getRep reps a
    decide (pa.1 < χ) && decide (pa.2 < χ) && pred pa &&
    (orbFn pa).all fun e => decide (e.1.1 < χ) && decide (e.1.2 < χ)) &&
  -- 2. Orbits are pairwise disjoint across distinct `a ≠ b`
  allBelow d (fun a =>
    let oa := orbFn (getRep reps a)
    allBelow d fun b =>
      if a == b then true
      else
        let ob := orbFn (getRep reps b)
        oa.all fun ea => ob.all fun eb => decide (ea.1 != eb.1)) &&
  -- 3. Every `(i, j) < χ × χ` satisfying `pred` lies in `orbFn (reps a)` for some `a < d`
  allBelow χ fun i => allBelow χ fun j =>
    if pred (i, j) then
      !(allBelow d fun a => (orbFn (getRep reps a)).all fun e => decide (e.1 != (i, j)))
    else true

/-- Entry `(i, j)` of the `32`-scaled expanded orbit vector `v_blk` (lazy `pow2Int`). -/
def expandOrbVec32Entry (g : WSymmGeom) (orbFn : ℕ × ℕ → List ((ℕ × ℕ) × ℤ × Bool))
    (reps : Array (ℕ × ℕ)) (v_blk : Array ℤ) (i j : ℕ) : ℤ :=
  let d := reps.size
  sumIntBelow d fun a =>
    let pa := getRep reps a
    (orbFn pa).foldl (fun acc e =>
      if e.1 == (i, j) then
        acc + e.2.1 * (if e.2.2 then pow2Int (Int.toNat (get1 g.h_arr pa.1 + get1 g.h_arr pa.2 + 6)) else 32) * get1 v_blk a
      else acc) 0

/-- Expand a compact orbit-representative integer vector `v_blk` to a `32`-scaled `χ × χ` integer array. -/
def expandOrbVec32 (g : WSymmGeom) (orbFn : ℕ × ℕ → List ((ℕ × ℕ) × ℤ × Bool))
    (reps : Array (ℕ × ℕ)) (v_blk : Array ℤ) : Array (Array ℤ) :=
  Array.ofFn fun i : Fin g.χ =>
    Array.ofFn fun j : Fin g.χ =>
      expandOrbVec32Entry g orbFn reps v_blk i.1 j.1

/-- Helper: conditional `foldl` accumulating `if cond e then f e else 0`. -/
lemma foldl_ite_eq_sum {α : Type*} (cond : α → Bool) (f : α → ℤ) (l : List α) :
    l.foldl (fun acc e => if cond e then acc + f e else acc) 0 =
      (l.map fun e => if cond e then f e else 0).sum := by
  have hgen : ∀ (acc : ℤ) (l : List α),
      l.foldl (fun a e => if cond e then a + f e else a) acc =
        acc + (l.map fun e => if cond e then f e else 0).sum := by
    intro acc l; induction l generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      cases cond x
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih acc
      · simp only [↓reduceIte]; rw [ih (acc + f x)]; ring
  simpa using hgen 0 l

/-- Helper: `foldl` linear accumulation over a list equals `List.sum`. -/
lemma foldl_add_eq_sum {α : Type*} (f : α → ℤ) (l : List α) :
    ∀ acc : ℤ, l.foldl (fun a e => a + f e) acc = acc + (l.map f).sum := by
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (acc + f x)]
    ring

/-- **Unified Orbit-Block Reduction Theorem (`quad_of_orbit_block`)**:
given ANY `W`-symmetric geometry `P`, a symmetry eigenspace predicate `pred`, an orbit generator
`orbFn` whose orbit lists have distinct entries, obey `x q = sgn * x pa`, obey `w2`-scaling, and
preserve the `S`-sum across orbits, proves that for EVERY `x` in that eigenspace:
1. `dotProduct x x = ∑ a, orbW a * (y a)^2`,
2. `dotProduct x (S.mulVec x) = dotProduct y (M_b.mulVec y)` with `M_bᵀ = M_b`, and
3. for any `v_blk`, the `32`-scaled expanded vector `v32` defines a unit vector `v_S` in the
   eigenspace with `dotProduct v_S x = (∑ a, orbW a * v_blk a * y a) / √(N_blk)`! -/
theorem quad_of_orbit_block {g : WSymmGeom} (P : WSymmGeomProps g)
    {pred : ℕ × ℕ → Bool} {orbFn : ℕ × ℕ → List ((ℕ × ℕ) × ℤ × Bool)} {reps : Array (ℕ × ℕ)}
    (hcov : checkOrbitCoverage g.χ pred orbFn reps = true)
    -- Structural properties of `orbFn` (proved once for `raw`, `J`, `K4`!)
    (hnodup : ∀ a : Fin reps.size, ((orbFn (getRep reps a.1)).map Prod.fst).Nodup)
    (hfirst : ∀ a : Fin reps.size, ∀ e ∈ orbFn (getRep reps a.1), e.2.1 = 1 ∨ e.2.1 = -1)
    (hw_rel : ∀ a : Fin reps.size, ∀ e ∈ orbFn (getRep reps a.1),
      ∀ (hi : e.1.1 < g.χ) (hj : e.1.2 < g.χ) (hpa1 : (getRep reps a.1).1 < g.χ) (hpa2 : (getRep reps a.1).2 < g.χ),
      let pa : Fin g.χ × Fin g.χ := (⟨(getRep reps a.1).1, hpa1⟩, ⟨(getRep reps a.1).2, hpa2⟩)
      let q : Fin g.χ × Fin g.χ := (⟨e.1.1, hi⟩, ⟨e.1.2, hj⟩)
      Real.sqrt (P.w pa.1 * P.w pa.2) * Real.sqrt (P.w q.1 * P.w q.2) =
        (if e.2.2 then 2 * P.u pa.1 * P.u pa.2 else P.w pa.1 * P.w pa.2) ∧
      Real.sqrt (P.w q.1 * P.w q.2) * (if e.2.2 then (2 : ℝ) ^ (P.h pa.1 + P.h pa.2 + 6) else 32) =
        32 * Real.sqrt (P.w pa.1 * P.w pa.2))
    (hS_orb_const : ∀ (a b : Fin reps.size) (e : (ℕ × ℕ) × ℤ × Bool),
      e ∈ orbFn (getRep reps a.1) →
      ∀ (hpa1 : (getRep reps a.1).1 < g.χ) (hpa2 : (getRep reps a.1).2 < g.χ)
        (he1 : e.1.1 < g.χ) (he2 : e.1.2 < g.χ),
      let S := simOfW (fun r => P.w r.1 * P.w r.2) (T_mps (matAOfArr g.χ g.A))
      let pa : Fin g.χ × Fin g.χ := (⟨(getRep reps a.1).1, hpa1⟩, ⟨(getRep reps a.1).2, hpa2⟩)
      let r : Fin g.χ × Fin g.χ := (⟨e.1.1, he1⟩, ⟨e.1.2, he2⟩)
      ((orbFn (getRep reps b.1)).map fun eb =>
        if h : eb.1.1 < g.χ ∧ eb.1.2 < g.χ then
          (e.2.1 : ℝ) * (eb.2.1 : ℝ) * S r (⟨eb.1.1, h.1⟩, ⟨eb.1.2, h.2⟩)
        else 0).sum =
      ((orbFn (getRep reps b.1)).map fun eb =>
        if h : eb.1.1 < g.χ ∧ eb.1.2 < g.χ then
          (eb.2.1 : ℝ) * S pa (⟨eb.1.1, h.1⟩, ⟨eb.1.2, h.2⟩)
        else 0).sum) :
    let d := reps.size
    let S := simOfW (fun r => P.w r.1 * P.w r.2) (T_mps (matAOfArr g.χ g.A))
    let M_b : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b => (orbM g orbFn reps a.1 b.1 : ℝ)
    M_bᵀ = M_b ∧
    (∀ (x : Fin g.χ × Fin g.χ → ℝ),
      (∀ p : Fin g.χ × Fin g.χ, pred (p.1.1, p.2.1) = false → x p = 0) →
      (∀ (a : Fin d) (e : (ℕ × ℕ) × ℤ × Bool) (_ : e ∈ orbFn (getRep reps a.1))
         (hpa1 : (getRep reps a.1).1 < g.χ) (hpa2 : (getRep reps a.1).2 < g.χ)
         (he1 : e.1.1 < g.χ) (he2 : e.1.2 < g.χ),
        x (⟨e.1.1, he1⟩, ⟨e.1.2, he2⟩) = (e.2.1 : ℝ) * x (⟨(getRep reps a.1).1, hpa1⟩, ⟨(getRep reps a.1).2, hpa2⟩)) →
      let y : Fin d → ℝ := fun a =>
        let pa := getRep reps a.1
        if h : pa.1 < g.χ ∧ pa.2 < g.χ then
          x (⟨pa.1, h.1⟩, ⟨pa.2, h.2⟩) / Real.sqrt (P.w ⟨pa.1, h.1⟩ * P.w ⟨pa.2, h.2⟩)
        else 0
      dotProduct x x = ∑ a : Fin d, (orbW g orbFn reps a.1 : ℝ) * (y a) ^ 2 ∧
      dotProduct x (S.mulVec x) = dotProduct y (M_b.mulVec y) ∧
      ∀ (v_blk : Array ℤ),
        let V32 := expandOrbVec32 g orbFn reps v_blk
        let v32_S : Fin g.χ × Fin g.χ → ℝ := fun p => Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V32 p
        dotProduct v32_S v32_S = 1024 * ∑ a : Fin d, (orbW g orbFn reps a.1 : ℝ) * (get1 v_blk a.1 : ℝ) ^ 2 ∧
        dotProduct v32_S x = 32 * ∑ a : Fin d, (orbW g orbFn reps a.1 : ℝ) * (get1 v_blk a.1 : ℝ) * y a) := by
  intro d S M_b
  -- Unpack coverage facts
  unfold checkOrbitCoverage at hcov
  simp only [Bool.and_eq_true] at hcov
  rcases hcov with ⟨⟨hvalid, hdisj⟩, hcover⟩
  have hrep_lt : ∀ a : Fin d, (getRep reps a.1).1 < g.χ ∧ (getRep reps a.1).2 < g.χ := fun a => by
    have ha := allBelow_eq_true.mp hvalid a
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ⟨ha.1.1.1, ha.1.1.2⟩
  have horb_lt : ∀ (a : Fin d) (e : (ℕ × ℕ) × ℤ × Bool), e ∈ orbFn (getRep reps a.1) →
      e.1.1 < g.χ ∧ e.1.2 < g.χ := fun a e he => by
    have ha := allBelow_eq_true.mp hvalid a
    simp only [Bool.and_eq_true] at ha
    have hmem := List.all_eq_true.mp ha.2 e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    exact hmem
  have horb_disj : ∀ (a b : Fin d), a ≠ b → ∀ ea ∈ orbFn (getRep reps a.1), ∀ eb ∈ orbFn (getRep reps b.1),
      ea.1 ≠ eb.1 := fun a b hab ea hea eb heb => by
    have h1 := allBelow_eq_true.mp (allBelow_eq_true.mp hdisj a) b
    have hbf : (a.1 == b.1) = false := beq_false_of_ne (fun h => hab (Fin.ext h))
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 ea hea) eb heb
    simp only [decide_eq_true_eq, bne_iff_ne] at h2
    exact h2
  -- Orbit finset `O a : Finset (Fin g.χ × Fin g.χ)`
  let toFinPair : ∀ (p : ℕ × ℕ), p.1 < g.χ ∧ p.2 < g.χ → Fin g.χ × Fin g.χ :=
    fun p h => (⟨p.1, h.1⟩, ⟨p.2, h.2⟩)
  let repF : Fin d → Fin g.χ × Fin g.χ := fun a => toFinPair (getRep reps a.1) (hrep_lt a)
  let orbPts : Fin d → List (Fin g.χ × Fin g.χ) := fun a =>
    (orbFn (getRep reps a.1)).pmap (fun e he => toFinPair e.1 (horb_lt a e he)) (fun _ h => h)
  have horbPts_nodup : ∀ a : Fin d, (orbPts a).Nodup := fun a => by
    have hnd := hnodup a
    rw [List.nodup_iff_injective_getElem] at hnd ⊢
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    have hlen : (orbPts a).length = (orbFn (getRep reps a.1)).length := List.length_pmap
    have hi' : i < ((orbFn (getRep reps a.1)).map Prod.fst).length := by simp; omega
    have hj' : j < ((orbFn (getRep reps a.1)).map Prod.fst).length := by simp; omega
    have hget : ((orbFn (getRep reps a.1)).map Prod.fst)[i]'hi' =
        ((orbFn (getRep reps a.1)).map Prod.fst)[j]'hj' := by
      simp only [List.getElem_map]
      have h1 := congrArg (fun p : Fin g.χ × Fin g.χ => (p.1.1, p.2.1)) hEq
      simpa [orbPts, toFinPair] using h1
    have hij := congrArg Fin.val (hnd (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) hget)
    exact Fin.ext hij
  let O : Fin d → Finset (Fin g.χ × Fin g.χ) := fun a => (orbPts a).toFinset
  have hO_sum : ∀ (a : Fin d) (f : Fin g.χ × Fin g.χ → ℝ),
      ∑ p ∈ O a, f p =
        ((orbFn (getRep reps a.1)).map fun e =>
          if h : e.1.1 < g.χ ∧ e.1.2 < g.χ then f (⟨e.1.1, h.1⟩, ⟨e.1.2, h.2⟩) else 0).sum := by
    intro a f
    dsimp only [O]
    rw [List.sum_toFinset _ (horbPts_nodup a)]
    dsimp only [orbPts]
    have hmap : ((orbFn (getRep reps a.1)).pmap (fun e he => toFinPair e.1 (horb_lt a e he)) (fun _ h => h)).map f =
        (orbFn (getRep reps a.1)).map fun e =>
          if h : e.1.1 < g.χ ∧ e.1.2 < g.χ then f (⟨e.1.1, h.1⟩, ⟨e.1.2, h.2⟩) else 0 := by
      rw [List.map_pmap]
      have hgen : ∀ (l : List ((ℕ × ℕ) × ℤ × Bool))
          (P_mem : ((ℕ × ℕ) × ℤ × Bool) → Prop)
          (hP : ∀ e, P_mem e → e.1.1 < g.χ ∧ e.1.2 < g.χ)
          (hl : ∀ e ∈ l, P_mem e),
          l.pmap (fun e he => f (toFinPair e.1 (hP e he))) hl =
          l.map (fun e => if h : e.1.1 < g.χ ∧ e.1.2 < g.χ then f (⟨e.1.1, h.1⟩, ⟨e.1.2, h.2⟩) else 0) := by
        intro l; induction l with
        | nil => intro _ _ _; rfl
        | cons x xs ih =>
          intro P_mem hP hl
          simp only [List.pmap, List.map, toFinPair]
          rw [dif_pos (hP x (hl x List.mem_cons_self))]
          exact congrArg₂ List.cons rfl (ih P_mem hP fun e he => hl e (List.mem_cons_of_mem _ he))
      exact hgen (orbFn (getRep reps a.1)) (fun e => e ∈ orbFn (getRep reps a.1)) (horb_lt a) (fun _ h => h)
    rw [hmap]
  -- Core entry identity: `M_b a b = √(w2 (repF a)) * √(w2 (repF b)) * ∑_{r ∈ O a} ∑_{s ∈ O b} χ_a(r) χ_b(s) S r s`
  have hMb_eq : ∀ a b : Fin d,
      M_b a b = Real.sqrt (P.w (repF a).1 * P.w (repF a).2) * Real.sqrt (P.w (repF b).1 * P.w (repF b).2) *
        ((orbFn (getRep reps a.1)).map fun ea =>
          if ha : ea.1.1 < g.χ ∧ ea.1.2 < g.χ then
            ((orbFn (getRep reps b.1)).map fun eb =>
              if hb : eb.1.1 < g.χ ∧ eb.1.2 < g.χ then
                (ea.2.1 : ℝ) * (eb.2.1 : ℝ) * S (⟨ea.1.1, ha.1⟩, ⟨ea.1.2, ha.2⟩) (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩)
              else 0).sum
          else 0).sum := by
    intro a b
    -- First simplify outer list sum using `hS_orb_const` -> `(orbFn a).length * inner_sum`!
    have houter :
        ((orbFn (getRep reps a.1)).map fun ea =>
          if ha : ea.1.1 < g.χ ∧ ea.1.2 < g.χ then
            ((orbFn (getRep reps b.1)).map fun eb =>
              if hb : eb.1.1 < g.χ ∧ eb.1.2 < g.χ then
                (ea.2.1 : ℝ) * (eb.2.1 : ℝ) * S (⟨ea.1.1, ha.1⟩, ⟨ea.1.2, ha.2⟩) (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩)
              else 0).sum
          else 0).sum =
        ((orbFn (getRep reps a.1)).length : ℝ) *
          ((orbFn (getRep reps b.1)).map fun eb =>
            if hb : eb.1.1 < g.χ ∧ eb.1.2 < g.χ then
              (eb.2.1 : ℝ) * S (repF a) (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩)
            else 0).sum := by
      have hconst : ∀ ea ∈ orbFn (getRep reps a.1),
          (if ha : ea.1.1 < g.χ ∧ ea.1.2 < g.χ then
            ((orbFn (getRep reps b.1)).map fun eb =>
              if hb : eb.1.1 < g.χ ∧ eb.1.2 < g.χ then
                (ea.2.1 : ℝ) * (eb.2.1 : ℝ) * S (⟨ea.1.1, ha.1⟩, ⟨ea.1.2, ha.2⟩) (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩)
              else 0).sum
          else 0) =
          ((orbFn (getRep reps b.1)).map fun eb =>
            if hb : eb.1.1 < g.χ ∧ eb.1.2 < g.χ then
              (eb.2.1 : ℝ) * S (repF a) (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩)
            else 0).sum := fun ea hea => by
        have ha := horb_lt a ea hea
        rw [dif_pos ha]
        exact hS_orb_const a b ea hea (hrep_lt a).1 (hrep_lt a).2 ha.1 ha.2
      rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, nsmul_eq_mul]
    rw [houter]
    -- Now match inner sum with `sumOrbMatEntry`!
    have hinner :
        Real.sqrt (P.w (repF a).1 * P.w (repF a).2) * Real.sqrt (P.w (repF b).1 * P.w (repF b).2) *
          ((orbFn (getRep reps b.1)).map fun eb =>
            if hb : eb.1.1 < g.χ ∧ eb.1.2 < g.χ then
              (eb.2.1 : ℝ) * S (repF a) (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩)
            else 0).sum =
        (sumOrbMatEntry g (getRep reps a.1) (getRep reps b.1) (orbFn (getRep reps b.1)) : ℝ) := by
      unfold sumOrbMatEntry
      rw [foldl_add_eq_sum, zero_add, Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun eb heb => ?_
      have hb := horb_lt b eb heb
      simp only [Function.comp_apply]
      rw [dif_pos hb]
      simp only [S, simOfW, Matrix.of_apply]
      have hpa_pos : 0 < Real.sqrt (P.w (repF a).1 * P.w (repF a).2) :=
        Real.sqrt_pos.mpr (mul_pos (P.hw_pos _) (P.hw_pos _))
      have hw_eb := (hw_rel b eb heb hb.1 hb.2 (hrep_lt b).1 (hrep_lt b).2).1
      have hT_eq : T_mps (matAOfArr g.χ g.A) (repF a) (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩) =
          (tEntryInt g.A (getRep reps a.1) eb.1 : ℝ) := by
        rw [tEntryInt_cast_real]
        simp [T_mps, Fin.sum_univ_three, matAOfArr, repF, toFinPair, Matrix.kroneckerMap_apply]
      have hw_cast : ((if eb.2.2 then 2 * get1 g.u_arr (getRep reps b.1).1 * get1 g.u_arr (getRep reps b.1).2
          else get1 g.w_arr (getRep reps b.1).1 * get1 g.w_arr (getRep reps b.1).2 : ℤ) : ℝ) =
          (if eb.2.2 then 2 * P.u (repF b).1 * P.u (repF b).2 else P.w (repF b).1 * P.w (repF b).2) := by
        cases eb.2.2 <;> simp [P.hw_eq, P.hu_eq, repF, toFinPair]
      have ht_ite : ((if tEntryInt g.A (getRep reps a.1) eb.1 == 0 then 0 else
          eb.2.1 * tEntryInt g.A (getRep reps a.1) eb.1 *
            (if eb.2.2 then 2 * get1 g.u_arr (getRep reps b.1).1 * get1 g.u_arr (getRep reps b.1).2
             else get1 g.w_arr (getRep reps b.1).1 * get1 g.w_arr (getRep reps b.1).2) : ℤ) : ℝ) =
          (eb.2.1 : ℝ) * (tEntryInt g.A (getRep reps a.1) eb.1 : ℝ) *
            ((if eb.2.2 then 2 * get1 g.u_arr (getRep reps b.1).1 * get1 g.u_arr (getRep reps b.1).2
              else get1 g.w_arr (getRep reps b.1).1 * get1 g.w_arr (getRep reps b.1).2 : ℤ) : ℝ) := by
        by_cases ht0 : tEntryInt g.A (getRep reps a.1) eb.1 = 0
        · simp [ht0]
        · have hbf : (tEntryInt g.A (getRep reps a.1) eb.1 == 0) = false := beq_false_of_ne ht0
          simp [hbf]
      rw [ht_ite, hw_cast]
      have hw_eb' : Real.sqrt (P.w (repF b).1 * P.w (repF b).2) *
          Real.sqrt (P.w ⟨eb.1.1, hb.1⟩ * P.w ⟨eb.1.2, hb.2⟩) =
          if eb.2.2 then 2 * P.u (repF b).1 * P.u (repF b).2 else P.w (repF b).1 * P.w (repF b).2 := hw_eb
      rw [← hw_eb', ← hT_eq]
      field_simp [hpa_pos.ne']
    simp only [M_b, Matrix.of_apply, orbM]
    rw [Int.cast_mul, Int.cast_natCast, ← hinner]
    ring
  -- Part 1: Symmetry `M_bᵀ = M_b` from `hMb_eq` and `Sᵀ = S`!
  have hS_symm : Sᵀ = S := by
    have hh := simOfW_isHermitian (fun r => P.w r.1 * P.w r.2)
      (fun r => mul_pos (P.hw_pos r.1) (P.hw_pos r.2)) (T_mps (matAOfArr g.χ g.A)) P.hW_T
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have hMb_symm : M_bᵀ = M_b := by
    ext a b
    simp only [Matrix.transpose_apply]
    rw [hMb_eq b a, hMb_eq a b]
    have hcomm : ∀ (l1 l2 : List ((ℕ × ℕ) × ℤ × Bool)) (f : ((ℕ × ℕ) × ℤ × Bool) → ((ℕ × ℕ) × ℤ × Bool) → ℝ),
        (l1.map fun x => (l2.map fun y => f x y).sum).sum =
        (l2.map fun y => (l1.map fun x => f x y).sum).sum := by
      intro l1; induction l1 with
      | nil => intro l2 f; simp [List.map_const']
      | cons x xs ih =>
        intro l2 f
        simp only [List.map_cons, List.sum_cons]
        rw [ih l2 f]
        clear ih
        induction l2 with
        | nil => simp
        | cons y ys ih2 => simp only [List.map_cons, List.sum_cons]; linarith
    have hswap :
        ((orbFn (getRep reps b.1)).map fun eb =>
          if hb : eb.1.1 < g.χ ∧ eb.1.2 < g.χ then
            ((orbFn (getRep reps a.1)).map fun ea =>
              if ha : ea.1.1 < g.χ ∧ ea.1.2 < g.χ then
                (eb.2.1 : ℝ) * (ea.2.1 : ℝ) * S (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩) (⟨ea.1.1, ha.1⟩, ⟨ea.1.2, ha.2⟩)
              else 0).sum
          else 0).sum =
        ((orbFn (getRep reps a.1)).map fun ea =>
          if ha : ea.1.1 < g.χ ∧ ea.1.2 < g.χ then
            ((orbFn (getRep reps b.1)).map fun eb =>
              if hb : eb.1.1 < g.χ ∧ eb.1.2 < g.χ then
                (ea.2.1 : ℝ) * (eb.2.1 : ℝ) * S (⟨ea.1.1, ha.1⟩, ⟨ea.1.2, ha.2⟩) (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩)
              else 0).sum
          else 0).sum := by
      have h1 : ∀ eb ∈ orbFn (getRep reps b.1),
          (if hb : eb.1.1 < g.χ ∧ eb.1.2 < g.χ then
            ((orbFn (getRep reps a.1)).map fun ea =>
              if ha : ea.1.1 < g.χ ∧ ea.1.2 < g.χ then
                (eb.2.1 : ℝ) * (ea.2.1 : ℝ) * S (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩) (⟨ea.1.1, ha.1⟩, ⟨ea.1.2, ha.2⟩)
              else 0).sum
          else 0) =
          ((orbFn (getRep reps a.1)).map fun ea =>
            if hb : eb.1.1 < g.χ ∧ eb.1.2 < g.χ then
              if ha : ea.1.1 < g.χ ∧ ea.1.2 < g.χ then
                (ea.2.1 : ℝ) * (eb.2.1 : ℝ) * S (⟨ea.1.1, ha.1⟩, ⟨ea.1.2, ha.2⟩) (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩)
              else 0
            else 0).sum := fun eb heb => by
        have hb := horb_lt b eb heb
        rw [dif_pos hb]
        congr 1; refine List.map_congr_left fun ea hea => ?_
        have ha := horb_lt a ea hea
        rw [dif_pos ha, dif_pos hb, dif_pos ha]
        have hSsym : S (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩) (⟨ea.1.1, ha.1⟩, ⟨ea.1.2, ha.2⟩) =
            S (⟨ea.1.1, ha.1⟩, ⟨ea.1.2, ha.2⟩) (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩) := by
          have := congrFun (congrFun hS_symm (⟨ea.1.1, ha.1⟩, ⟨ea.1.2, ha.2⟩)) (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩)
          simpa using this
        rw [hSsym]; ring
      rw [List.map_congr_left h1, hcomm]
      congr 1; refine List.map_congr_left fun ea hea => ?_
      have ha := horb_lt a ea hea
      rw [dif_pos ha]
      congr 1; refine List.map_congr_left fun eb heb => ?_
      have hb := horb_lt b eb heb
      rw [dif_pos hb, dif_pos ha, dif_pos hb]
    rw [hswap]; ring
  -- Part 2: Partition of support `Finset.univ.biUnion O`
  have hO_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d)) O := by
    intro a _ b _ hab
    change Disjoint (O a) (O b)
    rw [Finset.disjoint_left]
    intro p hpa hpb
    simp only [O, List.mem_toFinset, orbPts, List.mem_pmap] at hpa hpb
    rcases hpa with ⟨ea, hea, rfl⟩
    rcases hpb with ⟨eb, heb, hEq⟩
    have hp_eq : ea.1 = eb.1 := by
      have := congrArg (fun q : Fin g.χ × Fin g.χ => (q.1.1, q.2.1)) hEq
      simpa [toFinPair] using this.symm
    exact horb_disj a b hab ea hea eb heb hp_eq
  have hO_cover : ∀ p : Fin g.χ × Fin g.χ, pred (p.1.1, p.2.1) = true → p ∈ Finset.univ.biUnion O := by
    intro p hpred
    have hc := allBelow_eq_true.mp (allBelow_eq_true.mp hcover p.1) p.2
    simp only [hpred, ↓reduceIte, Bool.not_eq_true'] at hc
    by_contra hnot
    have hall : allBelow d (fun a => (orbFn (getRep reps a)).all fun e => decide (e.1 != (p.1.1, p.2.1))) = true := by
      rw [allBelow_eq_true]; intro a
      rw [List.all_eq_true]; intro e he
      simp only [decide_eq_true_eq, bne_iff_ne]
      intro heq
      apply hnot
      rw [Finset.mem_biUnion]
      refine ⟨a, Finset.mem_univ a, ?_⟩
      simp only [O, List.mem_toFinset, orbPts, List.mem_pmap]
      refine ⟨e, he, ?_⟩
      ext <;> simp [toFinPair, heq]
    rw [hall] at hc; cases hc
  refine ⟨hMb_symm, fun x hx_supp hx_eig => ?_⟩
  intro y
  have hsum_part : ∀ (f : Fin g.χ × Fin g.χ → ℝ),
      (∀ p, pred (p.1.1, p.2.1) = false → f p = 0) →
      ∑ p : Fin g.χ × Fin g.χ, f p = ∑ a : Fin d, ∑ p ∈ O a, f p := by
    intro f hf0
    rw [← Finset.sum_biUnion hO_disj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hpnot => ?_
    cases hp : pred (p.1.1, p.2.1)
    · exact hf0 p hp
    · exact absurd (hO_cover p hp) hpnot
  have hy_eq : ∀ a : Fin d, x (repF a) = Real.sqrt (P.w (repF a).1 * P.w (repF a).2) * y a := fun a => by
    have hs_pos : 0 < Real.sqrt (P.w (repF a).1 * P.w (repF a).2) :=
      Real.sqrt_pos.mpr (mul_pos (P.hw_pos _) (P.hw_pos _))
    dsimp only [y, repF, toFinPair]
    simp only [hrep_lt a, ↓reduceDIte]
    exact (mul_div_cancel₀ _ hs_pos.ne').symm
  -- Norm, `S`-quadratic form, and `v32_S` inner products!
  refine ⟨?_, ?_, fun v_blk => ?_⟩
  · -- 1. `dotProduct x x = ∑ a, orbW a * (y a)^2`
    change ∑ p : Fin g.χ × Fin g.χ, x p * x p = _
    rw [hsum_part _ (fun p hp => by rw [hx_supp p hp, zero_mul])]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hO_sum a (fun p => x p * x p)]
    have hconst : ∀ e ∈ orbFn (getRep reps a.1),
        (if h : e.1.1 < g.χ ∧ e.1.2 < g.χ then
          x (⟨e.1.1, h.1⟩, ⟨e.1.2, h.2⟩) * x (⟨e.1.1, h.1⟩, ⟨e.1.2, h.2⟩)
        else 0) = (P.w (repF a).1 * P.w (repF a).2) * (y a) ^ 2 := fun e he => by
      have hlt := horb_lt a e he
      rw [dif_pos hlt]
      rw [hx_eig a e he (hrep_lt a).1 (hrep_lt a).2 hlt.1 hlt.2]
      have he_sq : (e.2.1 : ℝ) * (e.2.1 : ℝ) = 1 := by
        rcases hfirst a e he with h1 | h1 <;> simp [h1]
      have hsq : Real.sqrt (P.w (repF a).1 * P.w (repF a).2) ^ 2 = P.w (repF a).1 * P.w (repF a).2 :=
        Real.sq_sqrt (mul_pos (P.hw_pos _) (P.hw_pos _)).le
      change ((e.2.1 : ℝ) * x (repF a)) * ((e.2.1 : ℝ) * x (repF a)) = _
      rw [hy_eq a]
      calc (e.2.1 : ℝ) * (Real.sqrt (P.w (repF a).1 * P.w (repF a).2) * y a) *
            ((e.2.1 : ℝ) * (Real.sqrt (P.w (repF a).1 * P.w (repF a).2) * y a))
          = ((e.2.1 : ℝ) * (e.2.1 : ℝ)) * Real.sqrt (P.w (repF a).1 * P.w (repF a).2) ^ 2 * (y a) ^ 2 := by ring
        _ = P.w (repF a).1 * P.w (repF a).2 * (y a) ^ 2 := by rw [he_sq, hsq, one_mul]
    rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, nsmul_eq_mul]
    simp only [orbW, Int.cast_mul, Int.cast_natCast, P.hw_eq, repF, toFinPair]
    ring
  · -- 2. `dotProduct x (S.mulVec x) = dotProduct y (M_b.mulVec y)`
    have hLHS : dotProduct x (S.mulVec x) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ r ∈ O a, ∑ s ∈ O b, x r * S r s * x s := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [hsum_part _ (fun p hp => Finset.sum_eq_zero fun q _ => by rw [hx_supp p hp, zero_mul])]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hinner : ∀ r ∈ O a, ∑ q, x r * (S r q * x q) = ∑ b : Fin d, ∑ s ∈ O b, x r * S r s * x s := fun r _ => by
        rw [hsum_part _ (fun q hq => by rw [hx_supp q hq, mul_zero, mul_zero])]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => by ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    rw [hLHS]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hMb_eq a b, hO_sum a]
    have hinner_O : ∀ ea ∈ orbFn (getRep reps a.1),
        (if ha : ea.1.1 < g.χ ∧ ea.1.2 < g.χ then
          ∑ s ∈ O b, x (⟨ea.1.1, ha.1⟩, ⟨ea.1.2, ha.2⟩) * S (⟨ea.1.1, ha.1⟩, ⟨ea.1.2, ha.2⟩) s * x s
        else 0) =
        (y a * Real.sqrt (P.w (repF a).1 * P.w (repF a).2)) *
        (y b * Real.sqrt (P.w (repF b).1 * P.w (repF b).2)) *
        (if ha : ea.1.1 < g.χ ∧ ea.1.2 < g.χ then
          ((orbFn (getRep reps b.1)).map fun eb =>
            if hb : eb.1.1 < g.χ ∧ eb.1.2 < g.χ then
              (ea.2.1 : ℝ) * (eb.2.1 : ℝ) * S (⟨ea.1.1, ha.1⟩, ⟨ea.1.2, ha.2⟩) (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩)
            else 0).sum
        else 0) := fun ea hea => by
      have ha := horb_lt a ea hea
      rw [dif_pos ha, dif_pos ha, hO_sum b]
      conv_rhs => rw [← List.sum_map_mul_left]
      congr 1; refine List.map_congr_left fun eb heb => ?_
      have hb := horb_lt b eb heb
      rw [dif_pos hb, dif_pos hb]
      rw [hx_eig a ea hea (hrep_lt a).1 (hrep_lt a).2 ha.1 ha.2,
          hx_eig b eb heb (hrep_lt b).1 (hrep_lt b).2 hb.1 hb.2]
      change ((ea.2.1 : ℝ) * x (repF a)) * S (⟨ea.1.1, ha.1⟩, ⟨ea.1.2, ha.2⟩) (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩) *
          ((eb.2.1 : ℝ) * x (repF b)) = _
      rw [hy_eq a, hy_eq b]; ring
    rw [List.map_congr_left hinner_O, List.sum_map_mul_left]
    ring
  · -- 3. `v32_S` norm and inner product with `x`!
    dsimp only
    let V32 := expandOrbVec32 g orbFn reps v_blk
    let v32_S : Fin g.χ × Fin g.χ → ℝ := fun p => Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V32 p
    -- Evaluate `V32` on any `p ∈ O a` and outside `⋃ O a`!
    have hV32_on : ∀ (a : Fin d) (e : (ℕ × ℕ) × ℤ × Bool) (he : e ∈ orbFn (getRep reps a.1)),
        let hlt := horb_lt a e he
        let p : Fin g.χ × Fin g.χ := (⟨e.1.1, hlt.1⟩, ⟨e.1.2, hlt.2⟩)
        v32_S p = 32 * (e.2.1 : ℝ) * (get1 v_blk a.1 : ℝ) * Real.sqrt (P.w (repF a).1 * P.w (repF a).2) := by
      intro a e he hlt p
      have hvec_val : vecOfMat2 g.χ V32 p =
          (e.2.1 : ℝ) * (if e.2.2 then (2 : ℝ) ^ (P.h (repF a).1 + P.h (repF a).2 + 6) else 32) *
            (get1 v_blk a.1 : ℝ) := by
        simp only [vecOfMat2, V32, expandOrbVec32, expandOrbVec32Entry, get2_ofFn, sumIntBelow_cast_real]
        rw [Finset.sum_eq_single a]
        · rw [foldl_ite_eq_sum]
          have hmem_uniq : ∀ l : List ((ℕ × ℕ) × ℤ × Bool),
              (l.map Prod.fst).Nodup → e ∈ l →
              (l.map fun e' =>
                if e'.1 == (p.1.1, p.2.1) then
                  e'.2.1 * (if e'.2.2 then pow2Int (Int.toNat (get1 g.h_arr (getRep reps a.1).1 +
                    get1 g.h_arr (getRep reps a.1).2 + 6)) else 32) * get1 v_blk a.1
                else 0).sum =
              e.2.1 * (if e.2.2 then pow2Int (Int.toNat (get1 g.h_arr (getRep reps a.1).1 +
                get1 g.h_arr (getRep reps a.1).2 + 6)) else 32) * get1 v_blk a.1 := by
            intro l; induction l with
            | nil => intro _ hmem; cases hmem
            | cons x xs ih =>
              intro hnd hmem
              simp only [List.map_cons, List.nodup_cons] at hnd
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · have h0 : (xs.map fun e' =>
                    if e'.1 == (p.1.1, p.2.1) then
                      e'.2.1 * (if e'.2.2 then pow2Int (Int.toNat (get1 g.h_arr (getRep reps a.1).1 +
                        get1 g.h_arr (getRep reps a.1).2 + 6)) else 32) * get1 v_blk a.1
                    else 0).sum = 0 := by
                  refine List.sum_eq_zero fun z hz => ?_
                  rcases List.mem_map.mp hz with ⟨e', he', rfl⟩
                  have hne : e'.1 ≠ (p.1.1, p.2.1) := fun h => hnd.1 (List.mem_map.mpr ⟨e', he', h⟩)
                  simp [beq_false_of_ne hne]
                have hx_eq : (e.1 == (p.1.1, p.2.1)) = true := beq_iff_eq.mpr rfl
                rw [h0, add_zero, hx_eq]; simp
              · have hne : x.1 ≠ (p.1.1, p.2.1) := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨e, hmem', rfl⟩)
                have hxf : (x.1 == (p.1.1, p.2.1)) = false := beq_false_of_ne hne
                rw [hxf]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
                exact ih hnd.2 hmem'
          rw [hmem_uniq _ (hnodup a) he]
          have hnn : 0 ≤ P.h (repF a).1 + P.h (repF a).2 + 6 := by
            have h1 := P.hh_ge (repF a).1; have h2 := P.hh_ge (repF a).2; omega
          have hpow : ((pow2Int (Int.toNat (get1 g.h_arr (getRep reps a.1).1 +
              get1 g.h_arr (getRep reps a.1).2 + 6)) : ℤ) : ℝ) =
              (2 : ℝ) ^ (P.h (repF a).1 + P.h (repF a).2 + 6) := by
            simp only [pow2Int, Int.cast_pow, Int.cast_ofNat]
            have heq : P.h (repF a).1 + P.h (repF a).2 + 6 =
                ((Int.toNat (get1 g.h_arr (getRep reps a.1).1 + get1 g.h_arr (getRep reps a.1).2 + 6) : ℕ) : ℤ) := by
              rw [Int.toNat_of_nonneg (by simpa [P.hh_eq, repF, toFinPair] using hnn)]
              simp [P.hh_eq, repF, toFinPair]
            conv_rhs => rw [heq, zpow_natCast]
          cases e.2.2
          · simp
          · simp only [↓reduceIte, Int.cast_mul, hpow]
        · intro b _ hba
          rw [foldl_ite_eq_sum]
          have hz : ((orbFn (getRep reps b.1)).map fun eb =>
              if eb.1 == (p.1.1, p.2.1) then
                eb.2.1 * (if eb.2.2 then pow2Int (Int.toNat (get1 g.h_arr (getRep reps b.1).1 +
                  get1 g.h_arr (getRep reps b.1).2 + 6)) else 32) * get1 v_blk b.1
              else 0).sum = 0 := by
            refine List.sum_eq_zero fun z hz => ?_
            rcases List.mem_map.mp hz with ⟨eb, heb, rfl⟩
            have hne : eb.1 ≠ (p.1.1, p.2.1) := fun h => horb_disj a b hba.symm e he eb heb h.symm
            simp [beq_false_of_ne hne]
          rw [hz, Int.cast_zero]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      dsimp only [v32_S]
      rw [hvec_val]
      have hw2 := (hw_rel a e he hlt.1 hlt.2 (hrep_lt a).1 (hrep_lt a).2).2
      calc Real.sqrt (P.w p.1 * P.w p.2) *
            ((e.2.1 : ℝ) * (if e.2.2 then (2 : ℝ) ^ (P.h (repF a).1 + P.h (repF a).2 + 6) else 32) *
              (get1 v_blk a.1 : ℝ))
          = (e.2.1 : ℝ) * (get1 v_blk a.1 : ℝ) *
              (Real.sqrt (P.w p.1 * P.w p.2) *
                (if e.2.2 then (2 : ℝ) ^ (P.h (repF a).1 + P.h (repF a).2 + 6) else 32)) := by ring
        _ = (e.2.1 : ℝ) * (get1 v_blk a.1 : ℝ) * (32 * Real.sqrt (P.w (repF a).1 * P.w (repF a).2)) := by
            rw [hw2]
        _ = 32 * (e.2.1 : ℝ) * (get1 v_blk a.1 : ℝ) * Real.sqrt (P.w (repF a).1 * P.w (repF a).2) := by ring
    have hV32_off : ∀ p : Fin g.χ × Fin g.χ, p ∉ Finset.univ.biUnion O → v32_S p = 0 := by
      intro p hpnot
      have h0 : vecOfMat2 g.χ V32 p = 0 := by
        simp only [vecOfMat2, V32, expandOrbVec32, expandOrbVec32Entry, get2_ofFn, sumIntBelow_cast_real]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [foldl_ite_eq_sum]
        have hz : ((orbFn (getRep reps a.1)).map fun e =>
            if e.1 == (p.1.1, p.2.1) then
              e.2.1 * (if e.2.2 then pow2Int (Int.toNat (get1 g.h_arr (getRep reps a.1).1 +
                get1 g.h_arr (getRep reps a.1).2 + 6)) else 32) * get1 v_blk a.1
            else 0).sum = 0 := by
          refine List.sum_eq_zero fun z hz => ?_
          rcases List.mem_map.mp hz with ⟨e, he, rfl⟩
          have hne : e.1 ≠ (p.1.1, p.2.1) := by
            intro heq; apply hpnot; rw [Finset.mem_biUnion]
            refine ⟨a, Finset.mem_univ a, ?_⟩
            simp only [O, List.mem_toFinset, orbPts, List.mem_pmap]
            refine ⟨e, he, ?_⟩; ext <;> simp [toFinPair, heq]
          simp [beq_false_of_ne hne]
        rw [hz, Int.cast_zero]
      simp [v32_S, h0]
    have hsum_v32 : ∀ (f : Fin g.χ × Fin g.χ → ℝ),
        (∀ p, p ∉ Finset.univ.biUnion O → f p = 0) →
        ∑ p : Fin g.χ × Fin g.χ, f p = ∑ a : Fin d, ∑ p ∈ O a, f p := by
      intro f hf0
      rw [← Finset.sum_biUnion hO_disj]
      symm; exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp => hf0 p hp
    constructor
    · change ∑ p : Fin g.χ × Fin g.χ, v32_S p * v32_S p = _
      rw [hsum_v32 _ (fun p hp => by rw [hV32_off p hp, zero_mul]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hO_sum a]
      have hconst : ∀ e ∈ orbFn (getRep reps a.1),
          (if h : e.1.1 < g.χ ∧ e.1.2 < g.χ then
            v32_S (⟨e.1.1, h.1⟩, ⟨e.1.2, h.2⟩) * v32_S (⟨e.1.1, h.1⟩, ⟨e.1.2, h.2⟩)
          else 0) = 1024 * (P.w (repF a).1 * P.w (repF a).2) * (get1 v_blk a.1 : ℝ) ^ 2 := fun e he => by
        have hlt := horb_lt a e he
        rw [dif_pos hlt]
        rw [hV32_on a e he]
        have he_sq : (e.2.1 : ℝ) * (e.2.1 : ℝ) = 1 := by
          rcases hfirst a e he with h1 | h1 <;> simp [h1]
        have hsq : Real.sqrt (P.w (repF a).1 * P.w (repF a).2) ^ 2 = P.w (repF a).1 * P.w (repF a).2 :=
          Real.sq_sqrt (mul_pos (P.hw_pos _) (P.hw_pos _)).le
        calc (32 * (e.2.1 : ℝ) * (get1 v_blk a.1 : ℝ) * Real.sqrt (P.w (repF a).1 * P.w (repF a).2)) *
              (32 * (e.2.1 : ℝ) * (get1 v_blk a.1 : ℝ) * Real.sqrt (P.w (repF a).1 * P.w (repF a).2))
            = 1024 * ((e.2.1 : ℝ) * (e.2.1 : ℝ)) * Real.sqrt (P.w (repF a).1 * P.w (repF a).2) ^ 2 *
                (get1 v_blk a.1 : ℝ) ^ 2 := by ring
          _ = 1024 * (P.w (repF a).1 * P.w (repF a).2) * (get1 v_blk a.1 : ℝ) ^ 2 := by rw [he_sq, hsq, mul_one]
      rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, nsmul_eq_mul]
      simp only [orbW, Int.cast_mul, Int.cast_natCast, P.hw_eq, repF, toFinPair]
      ring
    · change ∑ p : Fin g.χ × Fin g.χ, v32_S p * x p = _
      rw [hsum_v32 _ (fun p hp => by rw [hV32_off p hp, zero_mul]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hO_sum a]
      have hconst : ∀ e ∈ orbFn (getRep reps a.1),
          (if h : e.1.1 < g.χ ∧ e.1.2 < g.χ then
            v32_S (⟨e.1.1, h.1⟩, ⟨e.1.2, h.2⟩) * x (⟨e.1.1, h.1⟩, ⟨e.1.2, h.2⟩)
          else 0) = 32 * (P.w (repF a).1 * P.w (repF a).2) * (get1 v_blk a.1 : ℝ) * y a := fun e he => by
        have hlt := horb_lt a e he
        rw [dif_pos hlt]
        rw [hV32_on a e he, hx_eig a e he (hrep_lt a).1 (hrep_lt a).2 hlt.1 hlt.2]
        have he_sq : (e.2.1 : ℝ) * (e.2.1 : ℝ) = 1 := by
          rcases hfirst a e he with h1 | h1 <;> simp [h1]
        have hsq : Real.sqrt (P.w (repF a).1 * P.w (repF a).2) ^ 2 = P.w (repF a).1 * P.w (repF a).2 :=
          Real.sq_sqrt (mul_pos (P.hw_pos _) (P.hw_pos _)).le
        change (32 * (e.2.1 : ℝ) * (get1 v_blk a.1 : ℝ) * Real.sqrt (P.w (repF a).1 * P.w (repF a).2)) *
            ((e.2.1 : ℝ) * x (repF a)) = _
        rw [hy_eq a]
        calc (32 * (e.2.1 : ℝ) * (get1 v_blk a.1 : ℝ) * Real.sqrt (P.w (repF a).1 * P.w (repF a).2)) *
              ((e.2.1 : ℝ) * (Real.sqrt (P.w (repF a).1 * P.w (repF a).2) * y a))
            = 32 * ((e.2.1 : ℝ) * (e.2.1 : ℝ)) * Real.sqrt (P.w (repF a).1 * P.w (repF a).2) ^ 2 *
                (get1 v_blk a.1 : ℝ) * y a := by ring
          _ = 32 * (P.w (repF a).1 * P.w (repF a).2) * (get1 v_blk a.1 : ℝ) * y a := by rw [he_sq, hsq, mul_one]
      rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, nsmul_eq_mul]
      simp only [orbW, Int.cast_mul, Int.cast_natCast, P.hw_eq, repF, toFinPair]
      ring

/-! ### Specializations of `quad_of_orbit_block` to `Raw`, `J`, and `K4` -/

/-- Exact `w2` helper identities for `flip` pairs (`G` and `J`). -/
lemma w2_flip_identities {g : WSymmGeom} (P : WSymmGeomProps g) (p : Fin g.χ × Fin g.χ) :
    Real.sqrt (P.w p.1 * P.w p.2) * Real.sqrt (P.w (P.flip p.1) * P.w (P.flip p.2)) =
      2 * P.u p.1 * P.u p.2 ∧
    Real.sqrt (P.w (P.flip p.1) * P.w (P.flip p.2)) * (2 : ℝ) ^ (P.h p.1 + P.h p.2 + 6) =
      32 * Real.sqrt (P.w p.1 * P.w p.2) := by
  constructor
  · have h1 : (P.w p.1 * P.w p.2) * (P.w (P.flip p.1) * P.w (P.flip p.2)) = (2 * P.u p.1 * P.u p.2) ^ 2 := by
      have hu1 := P.hu_sq p.1; have hu2 := P.hu_sq p.2
      calc (P.w p.1 * P.w p.2) * (P.w (P.flip p.1) * P.w (P.flip p.2))
          = (P.w p.1 * P.w (P.flip p.1)) * (P.w p.2 * P.w (P.flip p.2)) := by ring
        _ = (2 * (P.u p.1) ^ 2) * (2 * (P.u p.2) ^ 2) := by rw [← hu1, ← hu2]
        _ = (2 * P.u p.1 * P.u p.2) ^ 2 := by ring
    rw [← Real.sqrt_mul (mul_pos (P.hw_pos _) (P.hw_pos _)).le, h1,
      Real.sqrt_sq (by have := P.hu_pos p.1; have := P.hu_pos p.2; positivity)]
  · have hw2 : P.w p.1 * P.w p.2 =
        ((2 : ℝ) ^ (P.h p.1 + P.h p.2 + 1)) ^ 2 * (P.w (P.flip p.1) * P.w (P.flip p.2)) := by
      have h1 := P.hw_zpow p.1; have h2 := P.hw_zpow p.2
      have hp2 : ((2 : ℝ) ^ (P.h p.1 + P.h p.2 + 1)) ^ 2 =
          (2 : ℝ) ^ (2 * P.h p.1 + 1) * (2 : ℝ) ^ (2 * P.h p.2 + 1) := by
        rw [← zpow_add₀ (by norm_num), ← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      rw [hp2, ← h1, ← h2]; ring
    have hsqrt : Real.sqrt (P.w p.1 * P.w p.2) =
        (2 : ℝ) ^ (P.h p.1 + P.h p.2 + 1) * Real.sqrt (P.w (P.flip p.1) * P.w (P.flip p.2)) := by
      rw [hw2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hsqrt]
    have hexp : (2 : ℝ) ^ (P.h p.1 + P.h p.2 + 6) = 32 * (2 : ℝ) ^ (P.h p.1 + P.h p.2 + 1) := by
      have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℤ) := by norm_num
      rw [this, ← zpow_add₀ (by norm_num)]; congr 1; ring
    rw [hexp]; ring

/-- Specialization 1: Raw positive-vector block (`3 ≤ h p.1 - h p.2`). -/
theorem rawBlock_posVec_bound {g : WSymmGeom} (P : WSymmGeomProps g)
    {reps : Array (ℕ × ℕ)} {u_vec : Array ℤ} {q_num q_den : ℤ}
    (hcov : checkOrbitCoverage g.χ (fun p => decide (3 ≤ get1 g.h_arr p.1 - get1 g.h_arr p.2))
      (fun p => [(p, 1, false)]) reps = true)
    (hpos : checkPosVecFn reps.size (orbM g (fun p => [(p, 1, false)]) reps)
      (orbW g (fun p => [(p, 1, false)]) reps) u_vec q_num q_den = true)
    (x : Fin g.χ × Fin g.χ → ℝ)
    (hx_supp : ∀ p : Fin g.χ × Fin g.χ, ¬(3 ≤ P.h p.1 - P.h p.2) → x p = 0) :
    let S := simOfW (fun r => P.w r.1 * P.w r.2) (T_mps (matAOfArr g.χ g.A))
    |dotProduct x (S.mulVec x)| ≤ ((q_num : ℝ) / (q_den : ℝ)) * dotProduct x x := by
  intro S
  have hblk := quad_of_orbit_block P hcov
    (fun a => by simp)
    (fun a e he => by simp at he; rcases he with rfl; left; rfl)
    (fun a e he hi hj hpa1 hpa2 => by
      simp at he; rcases he with rfl
      have hpa : (⟨(getRep reps a.1).1, hpa1⟩ : Fin g.χ) = ⟨(getRep reps a.1).1, hi⟩ := rfl
      have hpb : (⟨(getRep reps a.1).2, hpa2⟩ : Fin g.χ) = ⟨(getRep reps a.1).2, hj⟩ := rfl
      constructor
      · simp [Real.mul_self_sqrt (mul_pos (P.hw_pos _) (P.hw_pos _)).le]
      · simp [mul_comm])
    (fun a b e he hpa1 hpa2 he1 he2 => by simp at he; rcases he with rfl; simp)
  have h1 := hblk.2 x
    (fun p hp => hx_supp p (by simp only [decide_eq_false_iff_not, ← P.hh_eq] at hp; exact hp))
    (fun a e he hpa1 hpa2 he1 he2 => by simp at he; rcases he with rfl; simp)
  rw [h1.1, h1.2.1]
  exact quad_le_of_checkPosVecFn hpos _ hblk.1 (fun _ _ => rfl) _

/-- Specialization 2: `J`-involution block (`h p.1 - h p.2 = dh`, `τ ∈ {±1}`), supporting BOTH
positive-vector checks and scaled-rounded `LDLᵀ` checks (with optional rank-1 deflation). -/
theorem jBlock_quad_eq {g : WSymmGeom} (P : WSymmGeomProps g)
    {dh τ : ℤ} (hτ : τ = 1 ∨ τ = -1) {reps : Array (ℕ × ℕ)}
    (hcov : checkOrbitCoverage g.χ
      (fun p => decide (get1 g.h_arr p.1 - get1 g.h_arr p.2 == dh) &&
        decide (jPair g p != p || τ * pairSgnInt g p == 1))
      (jOrbitList g τ) reps = true) :
    let d := reps.size
    let S := simOfW (fun r => P.w r.1 * P.w r.2) (T_mps (matAOfArr g.χ g.A))
    let M_b : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b => (orbM g (jOrbitList g τ) reps a.1 b.1 : ℝ)
    M_bᵀ = M_b ∧
    ∀ (x : Fin g.χ × Fin g.χ → ℝ),
      (∀ p : Fin g.χ × Fin g.χ, P.h p.1 - P.h p.2 ≠ dh → x p = 0) →
      (∀ p : Fin g.χ × Fin g.χ, x (P.flip p.2, P.flip p.1) = (τ : ℝ) * (P.sgn p.1 * P.sgn p.2) * x p) →
      let y : Fin d → ℝ := fun a =>
        let pa := getRep reps a.1
        if h : pa.1 < g.χ ∧ pa.2 < g.χ then
          x (⟨pa.1, h.1⟩, ⟨pa.2, h.2⟩) / Real.sqrt (P.w ⟨pa.1, h.1⟩ * P.w ⟨pa.2, h.2⟩)
        else 0
      dotProduct x x = ∑ a : Fin d, (orbW g (jOrbitList g τ) reps a.1 : ℝ) * (y a) ^ 2 ∧
      dotProduct x (S.mulVec x) = dotProduct y (M_b.mulVec y) ∧
      ∀ (v_blk : Array ℤ),
        let V32 := expandOrbVec32 g (jOrbitList g τ) reps v_blk
        let v32_S : Fin g.χ × Fin g.χ → ℝ := fun p => Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V32 p
        dotProduct v32_S v32_S = 1024 * ∑ a : Fin d, (orbW g (jOrbitList g τ) reps a.1 : ℝ) * (get1 v_blk a.1 : ℝ) ^ 2 ∧
        dotProduct v32_S x = 32 * ∑ a : Fin d, (orbW g (jOrbitList g τ) reps a.1 : ℝ) * (get1 v_blk a.1 : ℝ) * y a := by
  intro d S M_b
  have hS_J : ∀ p q : Fin g.χ × Fin g.χ,
      S (P.flip p.2, P.flip p.1) (P.flip q.2, P.flip q.1) =
        (P.sgn p.1 * P.sgn p.2) * (P.sgn q.1 * P.sgn q.2) * S p q := fun p q => by
    have hSig : ∀ r s : Fin g.χ × Fin g.χ, S (r.2, r.1) (s.2, s.1) = S r s := fun r s => by
      simp only [S, simOfW, Matrix.of_apply, (T_and_B_sigma_inv _ 0 0 r s).1, mul_comm (P.w r.2), mul_comm (P.w s.2)]
    rw [hSig (P.flip p.1, P.flip p.2) (P.flip q.1, P.flip q.2)]
    exact P.hS_G p q
  have hblk := quad_of_orbit_block P hcov
    (fun a => by
      unfold jOrbitList; split_ifs with h
      · simp
      · have hne : jPair g (getRep reps a.1) ≠ getRep reps a.1 := fun heq => h (beq_iff_eq.mpr heq)
        simp [Ne.symm hne])
    (fun a e he => by
      have ha_lt : (getRep reps a.1).1 < g.χ ∧ (getRep reps a.1).2 < g.χ := by
        unfold checkOrbitCoverage at hcov; simp only [Bool.and_eq_true] at hcov
        have := allBelow_eq_true.mp hcov.1.1 a; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact ⟨this.1.1.1, this.1.1.2⟩
      unfold jOrbitList at he; split_ifs at he
      · simp at he; rcases he with rfl; left; rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · left; rfl
        · have hs1 : get1 g.sgn_arr (getRep reps a.1).1 = 1 ∨ get1 g.sgn_arr (getRep reps a.1).1 = -1 := by
            have := P.hsgn_sq ⟨(getRep reps a.1).1, ha_lt.1⟩
            rw [P.hsgn_eq] at this
            have hz : (get1 g.sgn_arr (getRep reps a.1).1) ^ 2 = 1 := by exact_mod_cast this
            exact sq_eq_one_iff.mp hz
          have hs2 : get1 g.sgn_arr (getRep reps a.1).2 = 1 ∨ get1 g.sgn_arr (getRep reps a.1).2 = -1 := by
            have := P.hsgn_sq ⟨(getRep reps a.1).2, ha_lt.2⟩
            rw [P.hsgn_eq] at this
            have hz : (get1 g.sgn_arr (getRep reps a.1).2) ^ 2 = 1 := by exact_mod_cast this
            exact sq_eq_one_iff.mp hz
          dsimp [pairSgnInt]; rcases hτ with rfl | rfl <;> rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;>
            simp [h1, h2])
    (fun a e he hi hj hpa1 hpa2 => by
      unfold jOrbitList at he; split_ifs at he
      · simp at he; rcases he with rfl
        exact ⟨by simp [Real.mul_self_sqrt (mul_pos (P.hw_pos _) (P.hw_pos _)).le], by simp [mul_comm]⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨by simp [Real.mul_self_sqrt (mul_pos (P.hw_pos _) (P.hw_pos _)).le], by simp [mul_comm]⟩
        · let pa : Fin g.χ × Fin g.χ := (⟨(getRep reps a.1).1, hpa1⟩, ⟨(getRep reps a.1).2, hpa2⟩)
          have hq1 : (⟨(jPair g (getRep reps a.1)).1, hi⟩ : Fin g.χ) = P.flip pa.2 := by
            ext; simp [jPair, P.hflip_eq, pa]
          have hq2 : (⟨(jPair g (getRep reps a.1)).2, hj⟩ : Fin g.χ) = P.flip pa.1 := by
            ext; simp [jPair, P.hflip_eq, pa]
          have hflp := w2_flip_identities P pa
          simp only [↓reduceIte, hq1, hq2, mul_comm (P.w (P.flip pa.2))]
          exact hflp)
    (fun a b e he hpa1 hpa2 he1 he2 => by
      let pa : Fin g.χ × Fin g.χ := (⟨(getRep reps a.1).1, hpa1⟩, ⟨(getRep reps a.1).2, hpa2⟩)
      unfold jOrbitList at he; split_ifs at he
      · simp at he; rcases he with rfl; simp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · simp
        · -- `e = (J pa, τ * σ(pa), true)`!
          have hr_eq : (⟨(jPair g (getRep reps a.1)).1, he1⟩, ⟨(jPair g (getRep reps a.1)).2, he2⟩) =
              (P.flip pa.2, P.flip pa.1) := by ext <;> simp [jPair, P.hflip_eq, pa]
          have hs_e : ((τ * pairSgnInt g (getRep reps a.1) : ℤ) : ℝ) =
              (τ : ℝ) * (P.sgn pa.1 * P.sgn pa.2) := by simp [pairSgnInt, P.hsgn_eq, pa]
          have hτ2 : (τ : ℝ) ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
          have hσa2 : (P.sgn pa.1 * P.sgn pa.2) ^ 2 = 1 := by
            rw [mul_pow, P.hsgn_sq, P.hsgn_sq, one_mul]
          -- Check the 1- or 2-element orbit `jOrbitList g τ (reps b)` directly!
          have hpb_lt : (getRep reps b.1).1 < g.χ ∧ (getRep reps b.1).2 < g.χ := by
            unfold checkOrbitCoverage at hcov; simp only [Bool.and_eq_true] at hcov
            have := allBelow_eq_true.mp hcov.1.1 b; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
            exact ⟨this.1.1.1, this.1.1.2⟩
          let pb : Fin g.χ × Fin g.χ := (⟨(getRep reps b.1).1, hpb_lt.1⟩, ⟨(getRep reps b.1).2, hpb_lt.2⟩)
          have hσb2 : (P.sgn pb.1 * P.sgn pb.2) ^ 2 = 1 := by
            rw [mul_pow, P.hsgn_sq, P.hsgn_sq, one_mul]
          have hjpb_lt : (jPair g (getRep reps b.1)).1 < g.χ ∧ (jPair g (getRep reps b.1)).2 < g.χ := by
            dsimp only [jPair]; rw [← P.hflip_eq pb.2, ← P.hflip_eq pb.1]; exact ⟨(P.flip pb.2).2, (P.flip pb.1).2⟩
          have hjpb_eq : (⟨(jPair g (getRep reps b.1)).1, hjpb_lt.1⟩, ⟨(jPair g (getRep reps b.1)).2, hjpb_lt.2⟩) =
              (P.flip pb.2, P.flip pb.1) := by ext <;> simp [jPair, P.hflip_eq, pb]
          unfold jOrbitList
          split_ifs with hfix
          · -- `J pb = pb`, so `τ * σ(pb) = 1`!
            have hpred_b : decide (get1 g.h_arr (getRep reps b.1).1 - get1 g.h_arr (getRep reps b.1).2 == dh) = true ∧
                decide (jPair g (getRep reps b.1) != getRep reps b.1 || τ * pairSgnInt g (getRep reps b.1) == 1) = true := by
              unfold checkOrbitCoverage at hcov; simp only [Bool.and_eq_true] at hcov
              have := allBelow_eq_true.mp hcov.1.1 b; simp only [Bool.and_eq_true] at this; exact this.1.2
            simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hpred_b
            have hfix_eq : jPair g (getRep reps b.1) = getRep reps b.1 := beq_iff_eq.mp hfix
            have hτσb : (τ : ℝ) * (P.sgn pb.1 * P.sgn pb.2) = 1 := by
              rcases hpred_b.2 with hne | heq1
              · exact absurd hfix_eq hne
              · have hc : ((τ * pairSgnInt g (getRep reps b.1) : ℤ) : ℝ) = 1 := by exact_mod_cast heq1
                simpa [pairSgnInt, P.hsgn_eq, pb] using hc
            have hpb_fix : (P.flip pb.2, P.flip pb.1) = pb := by
              rw [← hjpb_eq]; ext <;> simp [pb, hfix_eq]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            rw [dif_pos hpb_lt, dif_pos hpb_lt]
            simp only [Int.cast_one, one_mul, mul_one, hr_eq, hs_e]
            have hSJ := hS_J pa pb
            rw [hpb_fix] at hSJ
            change (τ : ℝ) * (P.sgn pa.1 * P.sgn pa.2) * S (P.flip pa.2, P.flip pa.1) pb = S pa pb
            rw [hSJ]
            calc (τ : ℝ) * (P.sgn pa.1 * P.sgn pa.2) * ((P.sgn pa.1 * P.sgn pa.2) * (P.sgn pb.1 * P.sgn pb.2) * S pa pb)
                = (P.sgn pa.1 * P.sgn pa.2) ^ 2 * ((τ : ℝ) * (P.sgn pb.1 * P.sgn pb.2)) * S pa pb := by ring
              _ = S pa pb := by rw [hσa2, hτσb, one_mul, one_mul]
          · -- 2-element orbit `{pb, J pb}`: applying `J` swaps the two terms identically!
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            rw [dif_pos hpb_lt, dif_pos hjpb_lt, dif_pos hpb_lt, dif_pos hjpb_lt]
            simp only [Int.cast_one, one_mul, mul_one, hr_eq, hs_e, hjpb_eq]
            have h1 := hS_J pa pb
            have h2 := hS_J pa (P.flip pb.2, P.flip pb.1)
            rw [P.hflip_inv, P.hflip_inv] at h2
            have hs_b : ((τ * pairSgnInt g (getRep reps b.1) : ℤ) : ℝ) = (τ : ℝ) * (P.sgn pb.1 * P.sgn pb.2) := by
              simp [pairSgnInt, P.hsgn_eq, pb]
            have hs_bf : P.sgn (P.flip pb.2) * P.sgn (P.flip pb.1) = P.sgn pb.1 * P.sgn pb.2 := by
              rw [P.hsgn_flip, P.hsgn_flip]; ring
            rw [hs_bf] at h2
            rw [hs_b]
            change (τ : ℝ) * (P.sgn pa.1 * P.sgn pa.2) * S (P.flip pa.2, P.flip pa.1) pb +
              (τ : ℝ) * (P.sgn pa.1 * P.sgn pa.2) * ((τ : ℝ) * (P.sgn pb.1 * P.sgn pb.2)) *
                S (P.flip pa.2, P.flip pa.1) (P.flip pb.2, P.flip pb.1) =
              S pa pb + (τ : ℝ) * (P.sgn pb.1 * P.sgn pb.2) * S pa (P.flip pb.2, P.flip pb.1)
            have ht1 : (τ : ℝ) * (P.sgn pa.1 * P.sgn pa.2) * S (P.flip pa.2, P.flip pa.1) pb =
                (τ : ℝ) * (P.sgn pb.1 * P.sgn pb.2) * S pa (P.flip pb.2, P.flip pb.1) := by
              rw [h2]
              calc (τ : ℝ) * (P.sgn pa.1 * P.sgn pa.2) *
                    ((P.sgn pa.1 * P.sgn pa.2) * (P.sgn pb.1 * P.sgn pb.2) * S pa (P.flip pb.2, P.flip pb.1))
                  = (P.sgn pa.1 * P.sgn pa.2) ^ 2 * ((τ : ℝ) * (P.sgn pb.1 * P.sgn pb.2) * S pa (P.flip pb.2, P.flip pb.1)) := by ring
                _ = (τ : ℝ) * (P.sgn pb.1 * P.sgn pb.2) * S pa (P.flip pb.2, P.flip pb.1) := by rw [hσa2, one_mul]
            have ht2 : (τ : ℝ) * (P.sgn pa.1 * P.sgn pa.2) * ((τ : ℝ) * (P.sgn pb.1 * P.sgn pb.2)) *
                S (P.flip pa.2, P.flip pa.1) (P.flip pb.2, P.flip pb.1) = S pa pb := by
              rw [h1]
              calc (τ : ℝ) * (P.sgn pa.1 * P.sgn pa.2) * ((τ : ℝ) * (P.sgn pb.1 * P.sgn pb.2)) *
                    ((P.sgn pa.1 * P.sgn pa.2) * (P.sgn pb.1 * P.sgn pb.2) * S pa pb)
                  = (τ : ℝ) ^ 2 * (P.sgn pa.1 * P.sgn pa.2) ^ 2 * (P.sgn pb.1 * P.sgn pb.2) ^ 2 * S pa pb := by ring
                _ = S pa pb := by rw [hτ2, hσa2, hσb2, one_mul, one_mul, one_mul]
            rw [ht1, ht2, add_comm])
  refine ⟨hblk.1, fun x hx_dh hx_J => ?_⟩
  refine hblk.2 x (fun p hp => ?_) (fun a e he hpa1 hpa2 he1 he2 => ?_)
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.or_eq_true, not_or,
      beq_iff_eq, bne_iff_ne, not_ne_iff] at hp
    rcases hp with hne | ⟨hfix, hnot1⟩
    · exact hx_dh p (by simpa [P.hh_eq] using hne)
    · have hJp : (P.flip p.2, P.flip p.1) = p := by
        ext
        · have := congrArg Prod.fst hfix; simpa [jPair, P.hflip_eq] using this
        · have := congrArg Prod.snd hfix; simpa [jPair, P.hflip_eq] using this
      have heig := hx_J p
      rw [hJp] at heig
      have hpm : (τ : ℝ) * (P.sgn p.1 * P.sgn p.2) = -1 := by
        have hsq : ((τ : ℝ) * (P.sgn p.1 * P.sgn p.2)) ^ 2 = 1 := by
          rw [mul_pow, mul_pow, P.hsgn_sq, P.hsgn_sq]; rcases hτ with rfl | rfl <;> norm_num
        rcases sq_eq_one_iff.mp hsq with h1 | hm1
        · exfalso; apply hnot1
          have hz : ((τ * pairSgnInt g (p.1.1, p.2.1) : ℤ) : ℝ) = (1 : ℤ) := by
            simpa [pairSgnInt, P.hsgn_eq] using h1
          exact_mod_cast hz
        · exact hm1
      rw [hpm] at heig; linarith
  · let pa : Fin g.χ × Fin g.χ := (⟨(getRep reps a.1).1, hpa1⟩, ⟨(getRep reps a.1).2, hpa2⟩)
    unfold jOrbitList at he; split_ifs at he
    · simp at he; rcases he with rfl; simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp
      · have hr_eq : (⟨(jPair g (getRep reps a.1)).1, he1⟩, ⟨(jPair g (getRep reps a.1)).2, he2⟩) =
            (P.flip pa.2, P.flip pa.1) := by ext <;> simp [jPair, P.hflip_eq, pa]
        rw [hr_eq, hx_J pa]
        simp [pairSgnInt, P.hsgn_eq, pa]

/-- Helper for `K4`-block compatibility predicate on `p : ℕ × ℕ`. -/
def k4Pred (g : WSymmGeom) (τS τG : ℤ) (p : ℕ × ℕ) : Bool :=
  let sg := pairSgnInt g p
  decide (get1 g.h_arr p.1 == get1 g.h_arr p.2) &&
  decide (sigPair p != p || τS == 1) &&
  decide (gPair g p != p || τG * sg == 1) &&
  decide (jPair g p != p || τS * τG * sg == 1)

set_option maxHeartbeats 600000 in
/-- Specialization 3: `K4 = ⟨Σ, G_S⟩` block (`h p.1 = h p.2`, `(τS, τG) ∈ {±1}^2`). -/
theorem k4Block_quad_eq {g : WSymmGeom} (P : WSymmGeomProps g)
    {τS τG : ℤ} (hτS : τS = 1 ∨ τS = -1) (hτG : τG = 1 ∨ τG = -1) {reps : Array (ℕ × ℕ)}
    (hcov : checkOrbitCoverage g.χ (k4Pred g τS τG) (k4OrbitList g τS τG) reps = true) :
    let d := reps.size
    let S := simOfW (fun r => P.w r.1 * P.w r.2) (T_mps (matAOfArr g.χ g.A))
    let M_b : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b => (orbM g (k4OrbitList g τS τG) reps a.1 b.1 : ℝ)
    M_bᵀ = M_b ∧
    ∀ (x : Fin g.χ × Fin g.χ → ℝ),
      (∀ p : Fin g.χ × Fin g.χ, P.h p.1 ≠ P.h p.2 → x p = 0) →
      (∀ p : Fin g.χ × Fin g.χ, x (p.2, p.1) = (τS : ℝ) * x p) →
      (∀ p : Fin g.χ × Fin g.χ, x (P.flip p.1, P.flip p.2) = (τG : ℝ) * (P.sgn p.1 * P.sgn p.2) * x p) →
      let y : Fin d → ℝ := fun a =>
        let pa := getRep reps a.1
        if h : pa.1 < g.χ ∧ pa.2 < g.χ then
          x (⟨pa.1, h.1⟩, ⟨pa.2, h.2⟩) / Real.sqrt (P.w ⟨pa.1, h.1⟩ * P.w ⟨pa.2, h.2⟩)
        else 0
      dotProduct x x = ∑ a : Fin d, (orbW g (k4OrbitList g τS τG) reps a.1 : ℝ) * (y a) ^ 2 ∧
      dotProduct x (S.mulVec x) = dotProduct y (M_b.mulVec y) ∧
      ∀ (v_blk : Array ℤ),
        let V32 := expandOrbVec32 g (k4OrbitList g τS τG) reps v_blk
        let v32_S : Fin g.χ × Fin g.χ → ℝ := fun p => Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V32 p
        dotProduct v32_S v32_S = 1024 * ∑ a : Fin d, (orbW g (k4OrbitList g τS τG) reps a.1 : ℝ) * (get1 v_blk a.1 : ℝ) ^ 2 ∧
        dotProduct v32_S x = 32 * ∑ a : Fin d, (orbW g (k4OrbitList g τS τG) reps a.1 : ℝ) * (get1 v_blk a.1 : ℝ) * y a := by
  intro d S M_b
  have hS_Sig : ∀ p q : Fin g.χ × Fin g.χ, S (p.2, p.1) (q.2, q.1) = S p q := fun p q => by
    simp only [S, simOfW, Matrix.of_apply, (T_and_B_sigma_inv _ 0 0 p q).1, mul_comm (P.w p.2), mul_comm (P.w q.2)]
  have hS_J : ∀ p q : Fin g.χ × Fin g.χ,
      S (P.flip p.2, P.flip p.1) (P.flip q.2, P.flip q.1) =
        (P.sgn p.1 * P.sgn p.2) * (P.sgn q.1 * P.sgn q.2) * S p q := fun p q => by
    rw [hS_Sig (P.flip p.1, P.flip p.2) (P.flip q.1, P.flip q.2)]
    exact P.hS_G p q
  have hτS2 : (τS : ℝ) ^ 2 = 1 := by rcases hτS with rfl | rfl <;> norm_num
  have hτG2 : (τG : ℝ) ^ 2 = 1 := by rcases hτG with rfl | rfl <;> norm_num
  -- Helper: on any compatible `pb`, the canonical `k4OrbitList` sum equals `(k_b / 4) * ∑_{g ∈ K4} χ(g) S(r, g pb)`!
  -- Because all 4 group elements `{1, Σ, G, J}` act on `pb` with consistent signs, every point in the orbit is hit `4 / k_b` times!
  have hk4_avg : ∀ (b : Fin d) (f : Fin g.χ × Fin g.χ → ℝ)
      (hpb_lt : (getRep reps b.1).1 < g.χ ∧ (getRep reps b.1).2 < g.χ),
      let pb : Fin g.χ × Fin g.χ := (⟨(getRep reps b.1).1, hpb_lt.1⟩, ⟨(getRep reps b.1).2, hpb_lt.2⟩)
      let σb : ℝ := P.sgn pb.1 * P.sgn pb.2
      (∀ (q : Fin g.χ × Fin g.χ), q = pb → True) →
      ((4 : ℝ) / ((k4OrbitList g τS τG (getRep reps b.1)).length : ℝ)) *
        ((k4OrbitList g τS τG (getRep reps b.1)).map fun eb =>
          if hb : eb.1.1 < g.χ ∧ eb.1.2 < g.χ then
            (eb.2.1 : ℝ) * f (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩)
          else 0).sum =
      f pb + (τS : ℝ) * f (pb.2, pb.1) + (τG : ℝ) * σb * f (P.flip pb.1, P.flip pb.2) +
        (τS : ℝ) * (τG : ℝ) * σb * f (P.flip pb.2, P.flip pb.1) := by
    intro b f hpb_lt pb σb _
    -- Extract compatibility of `pb` from `hcov`!
    have hpred_b : k4Pred g τS τG (getRep reps b.1) = true := by
      unfold checkOrbitCoverage at hcov; simp only [Bool.and_eq_true] at hcov
      have := allBelow_eq_true.mp hcov.1.1 b; simp only [Bool.and_eq_true] at this; exact this.1.2
    unfold k4Pred at hpred_b
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hpred_b
    rcases hpred_b with ⟨⟨⟨_, hcS⟩, hcG⟩, hcJ⟩
    have hpb_nat : getRep reps b.1 = (pb.1.1, pb.2.1) := rfl
    have hsp_lt : (sigPair (getRep reps b.1)).1 < g.χ ∧ (sigPair (getRep reps b.1)).2 < g.χ := ⟨pb.2.2, pb.1.2⟩
    have hgp_lt : (gPair g (getRep reps b.1)).1 < g.χ ∧ (gPair g (getRep reps b.1)).2 < g.χ := by
      dsimp only [gPair]; rw [← P.hflip_eq pb.1, ← P.hflip_eq pb.2]; exact ⟨(P.flip pb.1).2, (P.flip pb.2).2⟩
    have hjp_lt : (jPair g (getRep reps b.1)).1 < g.χ ∧ (jPair g (getRep reps b.1)).2 < g.χ := by
      dsimp only [jPair]; rw [← P.hflip_eq pb.2, ← P.hflip_eq pb.1]; exact ⟨(P.flip pb.2).2, (P.flip pb.1).2⟩
    have hsp_eq : (⟨(sigPair (getRep reps b.1)).1, hsp_lt.1⟩, ⟨(sigPair (getRep reps b.1)).2, hsp_lt.2⟩) = (pb.2, pb.1) := rfl
    have hgp_eq : (⟨(gPair g (getRep reps b.1)).1, hgp_lt.1⟩, ⟨(gPair g (getRep reps b.1)).2, hgp_lt.2⟩) =
        (P.flip pb.1, P.flip pb.2) := by ext <;> simp [gPair, P.hflip_eq, pb]
    have hjp_eq : (⟨(jPair g (getRep reps b.1)).1, hjp_lt.1⟩, ⟨(jPair g (getRep reps b.1)).2, hjp_lt.2⟩) =
        (P.flip pb.2, P.flip pb.1) := by ext <;> simp [jPair, P.hflip_eq, pb]
    have hsg_b : (pairSgnInt g (getRep reps b.1) : ℝ) = σb := by simp [pairSgnInt, P.hsgn_eq, σb, pb]
    -- Group structure of `{pb, Σ pb, G pb, J pb}`: case split on `Σ pb = pb` and `G pb = pb` and `G pb = Σ pb`!
    have hS_of : sigPair (getRep reps b.1) = getRep reps b.1 → (τS : ℝ) = 1 := fun h => by
      rcases hcS with hne | h1; exact absurd h hne; exact_mod_cast h1
    have hG_of : gPair g (getRep reps b.1) = getRep reps b.1 → (τG : ℝ) * σb = 1 := fun h => by
      rcases hcG with hne | h1; exact absurd h hne
      have hc : ((τG * pairSgnInt g (getRep reps b.1) : ℤ) : ℝ) = 1 := by exact_mod_cast h1
      simpa [hsg_b] using hc
    have hJ_of : jPair g (getRep reps b.1) = getRep reps b.1 → (τS : ℝ) * (τG : ℝ) * σb = 1 := fun h => by
      rcases hcJ with hne | h1; exact absurd h hne
      have hc : ((τS * τG * pairSgnInt g (getRep reps b.1) : ℤ) : ℝ) = 1 := by exact_mod_cast h1
      simpa [hsg_b] using hc
    -- Key equivalence between `G pb = Σ pb` and `J pb = pb`!
    have hGS_iff_J : gPair g (getRep reps b.1) = sigPair (getRep reps b.1) ↔ jPair g (getRep reps b.1) = getRep reps b.1 := by
      constructor <;> intro h <;> ext
      · have := congrArg Prod.snd h; simpa [gPair, sigPair, jPair] using this
      · have := congrArg Prod.fst h; simpa [gPair, sigPair, jPair] using this
      · have := congrArg Prod.snd h; simpa [gPair, sigPair, jPair] using this
      · have := congrArg Prod.fst h; simpa [gPair, sigPair, jPair] using this
    have hJS_iff_G : jPair g (getRep reps b.1) = sigPair (getRep reps b.1) ↔ gPair g (getRep reps b.1) = getRep reps b.1 := by
      constructor <;> intro h <;> ext
      · have := congrArg Prod.snd h; simpa [gPair, sigPair, jPair] using this
      · have := congrArg Prod.fst h; simpa [gPair, sigPair, jPair] using this
      · have := congrArg Prod.snd h; simpa [gPair, sigPair, jPair] using this
      · have := congrArg Prod.fst h; simpa [gPair, sigPair, jPair] using this
    have hJG_iff_S : jPair g (getRep reps b.1) = gPair g (getRep reps b.1) ↔ sigPair (getRep reps b.1) = getRep reps b.1 := by
      have hfinv1 := congrArg Fin.val (P.hflip_inv pb.1)
      have hfinv2 := congrArg Fin.val (P.hflip_inv pb.2)
      simp only [P.hflip_eq] at hfinv1 hfinv2
      constructor <;> intro h <;> ext
      · have h1 := congrArg Prod.fst h; dsimp [jPair, gPair] at h1
        have h2 := congrArg (getNat g.flip_arr) h1; rw [hfinv1, hfinv2] at h2; exact h2
      · have h1 := congrArg Prod.snd h; dsimp [jPair, gPair] at h1
        have h2 := congrArg (getNat g.flip_arr) h1; rw [hfinv1, hfinv2] at h2; exact h2
      · have h1 := congrArg Prod.fst h; dsimp [sigPair] at h1; dsimp [jPair, gPair]; rw [h1]
      · have h1 := congrArg Prod.snd h; dsimp [sigPair] at h1; dsimp [jPair, gPair]; rw [h1]
    have hf_S : sigPair (getRep reps b.1) = getRep reps b.1 → (pb.2, pb.1) = pb := fun h => by
      ext; exact congrArg Prod.fst h; exact congrArg Prod.snd h
    have hf_G : gPair g (getRep reps b.1) = getRep reps b.1 → (P.flip pb.1, P.flip pb.2) = pb := fun h => by
      rw [← hgp_eq]; ext <;> simp [pb, h]
    have hf_J : jPair g (getRep reps b.1) = getRep reps b.1 → (P.flip pb.2, P.flip pb.1) = pb := fun h => by
      rw [← hjp_eq]; ext <;> simp [pb, h]
    have hf_JS : gPair g (getRep reps b.1) = getRep reps b.1 → (P.flip pb.2, P.flip pb.1) = (pb.2, pb.1) := fun h => by
      have h1 := hJS_iff_G.mpr h; rw [← hjp_eq, ← hsp_eq]; ext <;> simp [h1]
    have hf_GS : jPair g (getRep reps b.1) = getRep reps b.1 → (P.flip pb.1, P.flip pb.2) = (pb.2, pb.1) := fun h => by
      have h1 := hGS_iff_J.mpr h; rw [← hgp_eq, ← hsp_eq]; ext <;> simp [h1]
    have hf_JG : sigPair (getRep reps b.1) = getRep reps b.1 → (P.flip pb.2, P.flip pb.1) = (P.flip pb.1, P.flip pb.2) := fun h => by
      have h1 := hJG_iff_S.mpr h; rw [← hjp_eq, ← hgp_eq]; ext <;> simp [h1]
    -- Now case split cleanly on the 3 booleans `Σ=1`, `G=1`, `J=1`!
    dsimp only [k4OrbitList]
    by_cases hS : sigPair (getRep reps b.1) = getRep reps b.1
    · by_cases hG : gPair g (getRep reps b.1) = getRep reps b.1
      · have hJ : jPair g (getRep reps b.1) = getRep reps b.1 := by
          rw [← hGS_iff_J, hG, hS]
        have h1 := hS_of hS; have h2 := hG_of hG; have h3 := hJ_of hJ
        simp only [hS, hG, hJ, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          List.append_nil, List.length_singleton, List.map_singleton, List.sum_singleton]
        rw [dif_pos hpb_lt]
        simp only [Int.cast_one, one_mul, hf_S hS, hf_G hG, hf_J hJ]
        rw [h1, h2, show (1 : ℝ) * (τG : ℝ) * σb = (τG : ℝ) * σb by ring, h2]; norm_num; ring
      · have hJG : jPair g (getRep reps b.1) = gPair g (getRep reps b.1) := hJG_iff_S.mpr hS
        have h1 := hS_of hS
        have hbfG : (gPair g (getRep reps b.1) != getRep reps b.1) = true := bne_iff_ne.mpr hG
        simp only [hS, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.append_nil, hbfG,
          Bool.and_self, hJG, Bool.and_false, List.cons_append, List.nil_append, List.length_cons,
          List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [dif_pos hpb_lt, dif_pos hgp_lt]
        simp only [hgp_eq, Int.cast_one, one_mul, Int.cast_mul, hsg_b, hf_S hS, hf_JG hS]
        rw [h1]; norm_num; ring
    · have hbfS : (sigPair (getRep reps b.1) != getRep reps b.1) = true := bne_iff_ne.mpr hS
      by_cases hG : gPair g (getRep reps b.1) = getRep reps b.1
      · have hJS : jPair g (getRep reps b.1) = sigPair (getRep reps b.1) := hJS_iff_G.mpr hG
        have h2 := hG_of hG
        simp only [hbfS, ↓reduceIte, hG, bne_self_eq_false, Bool.false_and, Bool.false_eq_true,
          List.append_nil, hJS, Bool.and_false, List.cons_append, List.nil_append, List.length_cons,
          List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [dif_pos hpb_lt, dif_pos hsp_lt]
        simp only [hsp_eq, Int.cast_one, one_mul, hf_G hG, hf_JS hG]
        rw [show (τS : ℝ) * (τG : ℝ) * σb = (τS : ℝ) * ((τG : ℝ) * σb) by ring, h2]; norm_num; ring
      · have hbfG : (gPair g (getRep reps b.1) != getRep reps b.1) = true := bne_iff_ne.mpr hG
        by_cases hJ : jPair g (getRep reps b.1) = getRep reps b.1
        · have hGS : gPair g (getRep reps b.1) = sigPair (getRep reps b.1) := hGS_iff_J.mpr hJ
          have h3 := hJ_of hJ
          simp only [hbfS, ↓reduceIte, hGS, bne_self_eq_false, Bool.and_false, Bool.false_eq_true,
            List.append_nil, hJ, Bool.false_and, List.cons_append, List.nil_append, List.length_cons,
            List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [dif_pos hpb_lt, dif_pos hsp_lt]
          simp only [hsp_eq, Int.cast_one, one_mul, hf_J hJ, hf_GS hJ]
          have hτGσ : (τG : ℝ) * σb = (τS : ℝ) := by
            have := congrArg (fun z => (τS : ℝ) * z) h3
            rw [show (τS : ℝ) * ((τS : ℝ) * (τG : ℝ) * σb) = (τS : ℝ) ^ 2 * ((τG : ℝ) * σb) by ring,
              hτS2, one_mul, mul_one] at this
            exact this
          rw [h3, hτGσ]; norm_num; ring
        · -- Full 4-element orbit!
          have hbfJ : (jPair g (getRep reps b.1) != getRep reps b.1) = true := bne_iff_ne.mpr hJ
          have hbfGS : (gPair g (getRep reps b.1) != sigPair (getRep reps b.1)) = true :=
            bne_iff_ne.mpr (fun h => hJ (hGS_iff_J.mp h))
          have hbfJS : (jPair g (getRep reps b.1) != sigPair (getRep reps b.1)) = true :=
            bne_iff_ne.mpr (fun h => hG (hJS_iff_G.mp h))
          have hbfJG : (jPair g (getRep reps b.1) != gPair g (getRep reps b.1)) = true :=
            bne_iff_ne.mpr (fun h => hS (hJG_iff_S.mp h))
          simp only [hbfS, hbfG, hbfGS, hbfJ, hbfJS, hbfJG, Bool.and_self, ↓reduceIte,
            List.cons_append, List.nil_append, List.length_cons, List.length_nil,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [dif_pos hpb_lt, dif_pos hsp_lt, dif_pos hgp_lt, dif_pos hjp_lt]
          simp only [hsp_eq, hgp_eq, hjp_eq, Int.cast_one, one_mul, Int.cast_mul, hsg_b]
          norm_num; ring
  have hblk := quad_of_orbit_block P hcov
    (fun a => by
      dsimp only [k4OrbitList]
      set p := getRep reps a.1
      set sp := sigPair p; set gp := gPair g p; set jp := jPair g p
      by_cases h1 : sp ≠ p <;> by_cases h2 : gp ≠ p ∧ gp ≠ sp <;>
        by_cases h3 : (jp ≠ p ∧ jp ≠ sp) ∧ jp ≠ gp
      all_goals
        simp only [bne_iff_ne, Bool.and_eq_true, h1, h2, h3, ↓reduceIte, List.append_nil,
          List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        try simp_all [Ne.symm])
    (fun a e he => by
      have ha_lt : (getRep reps a.1).1 < g.χ ∧ (getRep reps a.1).2 < g.χ := by
        unfold checkOrbitCoverage at hcov; simp only [Bool.and_eq_true] at hcov
        have := allBelow_eq_true.mp hcov.1.1 a; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact ⟨this.1.1.1, this.1.1.2⟩
      have hsg_pm : pairSgnInt g (getRep reps a.1) = 1 ∨ pairSgnInt g (getRep reps a.1) = -1 := by
        have h1 : (P.sgn ⟨(getRep reps a.1).1, ha_lt.1⟩) ^ 2 = 1 := P.hsgn_sq _
        have h2 : (P.sgn ⟨(getRep reps a.1).2, ha_lt.2⟩) ^ 2 = 1 := P.hsgn_sq _
        rw [P.hsgn_eq] at h1 h2
        have hz1 : (get1 g.sgn_arr (getRep reps a.1).1) ^ 2 = 1 := by exact_mod_cast h1
        have hz2 : (get1 g.sgn_arr (getRep reps a.1).2) ^ 2 = 1 := by exact_mod_cast h2
        rcases sq_eq_one_iff.mp hz1 with h1' | h1' <;> rcases sq_eq_one_iff.mp hz2 with h2' | h2' <;>
          simp [pairSgnInt, h1', h2']
      unfold k4OrbitList at he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with ((rfl | h2) | h3) | h4
      · left; rfl
      · split_ifs at h2
        · simp at h2; rcases h2 with rfl; exact hτS
        · simp at h2
      · split_ifs at h3
        · simp at h3; rcases h3 with rfl
          rcases hτG with rfl | rfl <;> rcases hsg_pm with hs | hs <;> simp [hs]
        · simp at h3
      · split_ifs at h4
        · simp at h4; rcases h4 with rfl
          rcases hτS with rfl | rfl <;> rcases hτG with rfl | rfl <;> rcases hsg_pm with hs | hs <;> simp [hs]
        · simp at h4)
    (fun a e he hi hj hpa1 hpa2 => by
      let pa : Fin g.χ × Fin g.χ := (⟨(getRep reps a.1).1, hpa1⟩, ⟨(getRep reps a.1).2, hpa2⟩)
      have hflp := w2_flip_identities P pa
      unfold k4OrbitList at he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with ((rfl | h2) | h3) | h4
      · exact ⟨by simp [Real.mul_self_sqrt (mul_pos (P.hw_pos _) (P.hw_pos _)).le], by simp [mul_comm]⟩
      · split_ifs at h2
        · simp at h2; rcases h2 with rfl
          have hq1 : (⟨(sigPair (getRep reps a.1)).1, hi⟩ : Fin g.χ) = pa.2 := rfl
          have hq2 : (⟨(sigPair (getRep reps a.1)).2, hj⟩ : Fin g.χ) = pa.1 := rfl
          simp only [Bool.false_eq_true, ↓reduceIte, hq1, hq2, mul_comm (P.w pa.2)]
          exact ⟨Real.mul_self_sqrt (mul_pos (P.hw_pos _) (P.hw_pos _)).le, mul_comm _ _⟩
        · simp at h2
      · split_ifs at h3
        · simp at h3; rcases h3 with rfl
          have hq1 : (⟨(gPair g (getRep reps a.1)).1, hi⟩ : Fin g.χ) = P.flip pa.1 := by
            ext; simp [gPair, P.hflip_eq, pa]
          have hq2 : (⟨(gPair g (getRep reps a.1)).2, hj⟩ : Fin g.χ) = P.flip pa.2 := by
            ext; simp [gPair, P.hflip_eq, pa]
          simp only [↓reduceIte, hq1, hq2]
          exact hflp
        · simp at h3
      · split_ifs at h4
        · simp at h4; rcases h4 with rfl
          have hq1 : (⟨(jPair g (getRep reps a.1)).1, hi⟩ : Fin g.χ) = P.flip pa.2 := by
            ext; simp [jPair, P.hflip_eq, pa]
          have hq2 : (⟨(jPair g (getRep reps a.1)).2, hj⟩ : Fin g.χ) = P.flip pa.1 := by
            ext; simp [jPair, P.hflip_eq, pa]
          simp only [↓reduceIte, hq1, hq2, mul_comm (P.w (P.flip pa.2))]
          exact hflp
        · simp at h4)
    (fun a b e he hpa1 hpa2 he1 he2 => by
      have hpb_lt : (getRep reps b.1).1 < g.χ ∧ (getRep reps b.1).2 < g.χ := by
        unfold checkOrbitCoverage at hcov; simp only [Bool.and_eq_true] at hcov
        have := allBelow_eq_true.mp hcov.1.1 b; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact ⟨this.1.1.1, this.1.1.2⟩
      let pa : Fin g.χ × Fin g.χ := (⟨(getRep reps a.1).1, hpa1⟩, ⟨(getRep reps a.1).2, hpa2⟩)
      let r : Fin g.χ × Fin g.χ := (⟨e.1.1, he1⟩, ⟨e.1.2, he2⟩)
      have hlen_pos : (0 : ℝ) < ((k4OrbitList g τS τG (getRep reps b.1)).length : ℝ) := by
        unfold k4OrbitList; simp only [List.length_append, List.length_singleton]; positivity
      have havg_r := hk4_avg b (fun q => (e.2.1 : ℝ) * S r q) hpb_lt (fun _ _ => trivial)
      have havg_a := hk4_avg b (fun q => S pa q) hpb_lt (fun _ _ => trivial)
      have hmul_ne : (4 : ℝ) / ((k4OrbitList g τS τG (getRep reps b.1)).length : ℝ) ≠ 0 :=
        div_ne_zero (by norm_num) hlen_pos.ne'
      -- Simplify `havg_r` LHS to `(4/len) * LHS` and `havg_a` LHS to `(4/len) * RHS`!
      have hlhs_r : ((k4OrbitList g τS τG (getRep reps b.1)).map fun eb =>
          if hb : eb.1.1 < g.χ ∧ eb.1.2 < g.χ then
            (eb.2.1 : ℝ) * ((e.2.1 : ℝ) * S r (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩))
          else 0).sum =
        ((k4OrbitList g τS τG (getRep reps b.1)).map fun eb =>
          if hb : eb.1.1 < g.χ ∧ eb.1.2 < g.χ then
            (e.2.1 : ℝ) * (eb.2.1 : ℝ) * S r (⟨eb.1.1, hb.1⟩, ⟨eb.1.2, hb.2⟩)
          else 0).sum := by
        congr 1; refine List.map_congr_left fun eb _ => ?_; split_ifs <;> ring
      rw [hlhs_r] at havg_r
      -- Prove the 4-term `K4` average for `(e.2.1, r)` equals the 4-term average for `(1, pa)`!
      let pb : Fin g.χ × Fin g.χ := (⟨(getRep reps b.1).1, hpb_lt.1⟩, ⟨(getRep reps b.1).2, hpb_lt.2⟩)
      let σa : ℝ := P.sgn pa.1 * P.sgn pa.2
      let σb : ℝ := P.sgn pb.1 * P.sgn pb.2
      have hσa2 : σa ^ 2 = 1 := by dsimp [σa]; rw [mul_pow, P.hsgn_sq, P.hsgn_sq, one_mul]
      have hσb2 : σb ^ 2 = 1 := by dsimp [σb]; rw [mul_pow, P.hsgn_sq, P.hsgn_sq, one_mul]
      have h4_eq :
          (e.2.1 : ℝ) * S r pb + (τS : ℝ) * ((e.2.1 : ℝ) * S r (pb.2, pb.1)) +
            (τG : ℝ) * σb * ((e.2.1 : ℝ) * S r (P.flip pb.1, P.flip pb.2)) +
            (τS : ℝ) * (τG : ℝ) * σb * ((e.2.1 : ℝ) * S r (P.flip pb.2, P.flip pb.1)) =
          S pa pb + (τS : ℝ) * S pa (pb.2, pb.1) +
            (τG : ℝ) * σb * S pa (P.flip pb.1, P.flip pb.2) +
            (τS : ℝ) * (τG : ℝ) * σb * S pa (P.flip pb.2, P.flip pb.1) := by
        unfold k4OrbitList at he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with ((rfl | h2) | h3) | h4
        · have hrp : r = pa := rfl
          simp [hrp]
        · split_ifs at h2
          · simp at h2; rcases h2 with rfl
            have hrp : r = (pa.2, pa.1) := rfl
            rw [hrp]
            have h1 := hS_Sig pa pb
            have h2' := hS_Sig pa (pb.2, pb.1)
            have h3' := hS_Sig pa (P.flip pb.1, P.flip pb.2)
            have h4' := hS_Sig pa (P.flip pb.2, P.flip pb.1)
            dsimp only at h2' h3' h4'
            rw [h2', h1, h4', h3']
            linear_combination (S pa pb + (τG : ℝ) * σb * S pa (P.flip pb.1, P.flip pb.2)) * (hτS2)
          · simp at h2
        · split_ifs at h3
          · simp at h3; rcases h3 with rfl
            have hrp : r = (P.flip pa.1, P.flip pa.2) := by ext <;> simp [r, gPair, P.hflip_eq, pa]
            have hse : ((τG * pairSgnInt g (getRep reps a.1) : ℤ) : ℝ) = (τG : ℝ) * σa := by
              simp [pairSgnInt, P.hsgn_eq, σa, pa]
            rw [hrp, hse]
            have h1 := P.hS_G pa pb
            have h2' := P.hS_G pa (pb.2, pb.1)
            have h3' := P.hS_G pa (P.flip pb.1, P.flip pb.2)
            have h4' := P.hS_G pa (P.flip pb.2, P.flip pb.1)
            rw [P.hflip_inv, P.hflip_inv] at h3' h4'
            have hs_bf : P.sgn (P.flip pb.1) * P.sgn (P.flip pb.2) = σb := by
              rw [P.hsgn_flip, P.hsgn_flip]; dsimp [σb]; ring
            have hs_bf2 : P.sgn (P.flip pb.2) * P.sgn (P.flip pb.1) = σb := by
              rw [P.hsgn_flip, P.hsgn_flip]; dsimp [σb]; ring
            have hs_bs : P.sgn pb.2 * P.sgn pb.1 = σb := by dsimp [σb]; ring
            change (τG : ℝ) * σa * S (P.flip pa.1, P.flip pa.2) pb +
              (τS : ℝ) * ((τG : ℝ) * σa * S (P.flip pa.1, P.flip pa.2) (pb.2, pb.1)) +
              (τG : ℝ) * σb * ((τG : ℝ) * σa * S (P.flip pa.1, P.flip pa.2) (P.flip pb.1, P.flip pb.2)) +
              (τS : ℝ) * (τG : ℝ) * σb * ((τG : ℝ) * σa * S (P.flip pa.1, P.flip pa.2) (P.flip pb.2, P.flip pb.1)) = _
            rw [show S (P.flip pa.1, P.flip pa.2) pb = σa * σb * S pa (P.flip pb.1, P.flip pb.2) by
                  simpa [S, σa, hs_bf] using h3',
                show S (P.flip pa.1, P.flip pa.2) (pb.2, pb.1) = σa * σb * S pa (P.flip pb.2, P.flip pb.1) by
                  simpa [S, σa, hs_bf2] using h4',
                show S (P.flip pa.1, P.flip pa.2) (P.flip pb.1, P.flip pb.2) = σa * σb * S pa pb by
                  simpa [S, σa, σb] using h1,
                show S (P.flip pa.1, P.flip pa.2) (P.flip pb.2, P.flip pb.1) = σa * σb * S pa (pb.2, pb.1) by
                  simpa [S, σa, hs_bs] using h2']
            have hT1 : (τG : ℝ) * σa * (σa * σb * S pa (P.flip pb.1, P.flip pb.2)) =
                (τG : ℝ) * σb * S pa (P.flip pb.1, P.flip pb.2) := by
              calc _ = σa ^ 2 * ((τG : ℝ) * σb * S pa (P.flip pb.1, P.flip pb.2)) := by ring
                _ = _ := by rw [hσa2, one_mul]
            have hT2 : (τS : ℝ) * ((τG : ℝ) * σa * (σa * σb * S pa (P.flip pb.2, P.flip pb.1))) =
                (τS : ℝ) * (τG : ℝ) * σb * S pa (P.flip pb.2, P.flip pb.1) := by
              calc _ = σa ^ 2 * ((τS : ℝ) * (τG : ℝ) * σb * S pa (P.flip pb.2, P.flip pb.1)) := by ring
                _ = _ := by rw [hσa2, one_mul]
            have hT3 : (τG : ℝ) * σb * ((τG : ℝ) * σa * (σa * σb * S pa pb)) = S pa pb := by
              calc _ = (τG : ℝ) ^ 2 * σa ^ 2 * σb ^ 2 * S pa pb := by ring
                _ = S pa pb := by rw [hτG2, hσa2, hσb2, one_mul, one_mul, one_mul]
            have hT4 : (τS : ℝ) * (τG : ℝ) * σb * ((τG : ℝ) * σa * (σa * σb * S pa (pb.2, pb.1))) =
                (τS : ℝ) * S pa (pb.2, pb.1) := by
              calc _ = (τG : ℝ) ^ 2 * σa ^ 2 * σb ^ 2 * ((τS : ℝ) * S pa (pb.2, pb.1)) := by ring
                _ = _ := by rw [hτG2, hσa2, hσb2, one_mul, one_mul, one_mul]
            rw [hT1, hT2, hT3, hT4]; ring
          · simp at h3
        · split_ifs at h4
          · simp at h4; rcases h4 with rfl
            have hrp : r = (P.flip pa.2, P.flip pa.1) := by ext <;> simp [r, jPair, P.hflip_eq, pa]
            have hse : ((τS * τG * pairSgnInt g (getRep reps a.1) : ℤ) : ℝ) = (τS : ℝ) * (τG : ℝ) * σa := by
              simp [pairSgnInt, P.hsgn_eq, σa, pa]
            rw [hrp, hse]
            have h1 := hS_J pa pb
            have h2' := hS_J pa (pb.2, pb.1)
            have h3' := hS_J pa (P.flip pb.1, P.flip pb.2)
            have h4' := hS_J pa (P.flip pb.2, P.flip pb.1)
            rw [P.hflip_inv, P.hflip_inv] at h3' h4'
            have hs_bf : P.sgn (P.flip pb.1) * P.sgn (P.flip pb.2) = σb := by
              rw [P.hsgn_flip, P.hsgn_flip]; dsimp [σb]; ring
            have hs_bf2 : P.sgn (P.flip pb.2) * P.sgn (P.flip pb.1) = σb := by
              rw [P.hsgn_flip, P.hsgn_flip]; dsimp [σb]; ring
            have hs_bs : P.sgn pb.2 * P.sgn pb.1 = σb := by dsimp [σb]; ring
            change (τS : ℝ) * (τG : ℝ) * σa * S (P.flip pa.2, P.flip pa.1) pb +
              (τS : ℝ) * ((τS : ℝ) * (τG : ℝ) * σa * S (P.flip pa.2, P.flip pa.1) (pb.2, pb.1)) +
              (τG : ℝ) * σb * ((τS : ℝ) * (τG : ℝ) * σa * S (P.flip pa.2, P.flip pa.1) (P.flip pb.1, P.flip pb.2)) +
              (τS : ℝ) * (τG : ℝ) * σb * ((τS : ℝ) * (τG : ℝ) * σa * S (P.flip pa.2, P.flip pa.1) (P.flip pb.2, P.flip pb.1)) = _
            rw [show S (P.flip pa.2, P.flip pa.1) pb = σa * σb * S pa (P.flip pb.2, P.flip pb.1) by
                  simpa [S, σa, hs_bf2] using h4',
                show S (P.flip pa.2, P.flip pa.1) (pb.2, pb.1) = σa * σb * S pa (P.flip pb.1, P.flip pb.2) by
                  simpa [S, σa, hs_bf] using h3',
                show S (P.flip pa.2, P.flip pa.1) (P.flip pb.1, P.flip pb.2) = σa * σb * S pa (pb.2, pb.1) by
                  simpa [S, σa, hs_bs] using h2',
                show S (P.flip pa.2, P.flip pa.1) (P.flip pb.2, P.flip pb.1) = σa * σb * S pa pb by
                  simpa [S, σa, σb] using h1]
            have hT1 : (τS : ℝ) * (τG : ℝ) * σa * (σa * σb * S pa (P.flip pb.2, P.flip pb.1)) =
                (τS : ℝ) * (τG : ℝ) * σb * S pa (P.flip pb.2, P.flip pb.1) := by
              calc _ = σa ^ 2 * ((τS : ℝ) * (τG : ℝ) * σb * S pa (P.flip pb.2, P.flip pb.1)) := by ring
                _ = _ := by rw [hσa2, one_mul]
            have hT2 : (τS : ℝ) * ((τS : ℝ) * (τG : ℝ) * σa * (σa * σb * S pa (P.flip pb.1, P.flip pb.2))) =
                (τG : ℝ) * σb * S pa (P.flip pb.1, P.flip pb.2) := by
              calc _ = (τS : ℝ) ^ 2 * σa ^ 2 * ((τG : ℝ) * σb * S pa (P.flip pb.1, P.flip pb.2)) := by ring
                _ = _ := by rw [hτS2, hσa2, one_mul, one_mul]
            have hT3 : (τG : ℝ) * σb * ((τS : ℝ) * (τG : ℝ) * σa * (σa * σb * S pa (pb.2, pb.1))) =
                (τS : ℝ) * S pa (pb.2, pb.1) := by
              calc _ = (τG : ℝ) ^ 2 * σa ^ 2 * σb ^ 2 * ((τS : ℝ) * S pa (pb.2, pb.1)) := by ring
                _ = _ := by rw [hτG2, hσa2, hσb2, one_mul, one_mul, one_mul]
            have hT4 : (τS : ℝ) * (τG : ℝ) * σb * ((τS : ℝ) * (τG : ℝ) * σa * (σa * σb * S pa pb)) = S pa pb := by
              calc _ = (τS : ℝ) ^ 2 * (τG : ℝ) ^ 2 * σa ^ 2 * σb ^ 2 * S pa pb := by ring
                _ = S pa pb := by rw [hτS2, hτG2, hσa2, hσb2, one_mul, one_mul, one_mul, one_mul]
            rw [hT1, hT2, hT3, hT4]; ring
          · simp at h4
      exact mul_left_cancel₀ hmul_ne (havg_r.trans (h4_eq.trans havg_a.symm)))
  refine ⟨hblk.1, fun x hx_h hx_S hx_G => ?_⟩
  have hx_J : ∀ p : Fin g.χ × Fin g.χ,
      x (P.flip p.2, P.flip p.1) = (τS : ℝ) * (τG : ℝ) * (P.sgn p.1 * P.sgn p.2) * x p := fun p => by
    rw [hx_S (P.flip p.1, P.flip p.2), hx_G p]; ring
  refine hblk.2 x (fun p hp => ?_) (fun a e he hpa1 hpa2 he1 he2 => ?_)
  · unfold k4Pred at hp
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.or_eq_true, not_or,
      beq_iff_eq, bne_iff_ne, not_ne_iff] at hp
    rcases hp with ((hne | ⟨hfixS, hnotS⟩) | ⟨hfixG, hnotG⟩) | ⟨hfixJ, hnotJ⟩
    · exact hx_h p (by simpa [P.hh_eq] using hne)
    · have hSp : (p.2, p.1) = p := by
        ext; exact congrArg Prod.fst hfixS; exact congrArg Prod.snd hfixS
      have h1 := hx_S p; rw [hSp] at h1
      rcases hτS with hτ1 | hτm
      · exact absurd hτ1 hnotS
      · rw [hτm] at h1; norm_num at h1; linarith
    · have hGp : (P.flip p.1, P.flip p.2) = p := by
        ext <;> [have := congrArg Prod.fst hfixG; have := congrArg Prod.snd hfixG] <;>
          simpa [gPair, P.hflip_eq] using this
      have h1 := hx_G p; rw [hGp] at h1
      have hsq : ((τG : ℝ) * (P.sgn p.1 * P.sgn p.2)) ^ 2 = 1 := by
        rw [mul_pow, mul_pow, P.hsgn_sq, P.hsgn_sq, hτG2]; ring
      rcases sq_eq_one_iff.mp hsq with hpos | hneg
      · exfalso; apply hnotG
        have hz : ((τG * pairSgnInt g (p.1.1, p.2.1) : ℤ) : ℝ) = (1 : ℤ) := by
          simpa [pairSgnInt, P.hsgn_eq] using hpos
        exact_mod_cast hz
      · rw [hneg] at h1; linarith
    · have hJp : (P.flip p.2, P.flip p.1) = p := by
        ext <;> [have := congrArg Prod.fst hfixJ; have := congrArg Prod.snd hfixJ] <;>
          simpa [jPair, P.hflip_eq] using this
      have h1 := hx_J p; rw [hJp] at h1
      have hsq : ((τS : ℝ) * (τG : ℝ) * (P.sgn p.1 * P.sgn p.2)) ^ 2 = 1 := by
        rw [mul_pow, mul_pow, mul_pow, P.hsgn_sq, P.hsgn_sq, hτS2, hτG2]; ring
      rcases sq_eq_one_iff.mp hsq with hpos | hneg
      · exfalso; apply hnotJ
        have hz : ((τS * τG * pairSgnInt g (p.1.1, p.2.1) : ℤ) : ℝ) = (1 : ℤ) := by
          simpa [pairSgnInt, P.hsgn_eq] using hpos
        exact_mod_cast hz
      · rw [hneg] at h1; linarith
  · let pa : Fin g.χ × Fin g.χ := (⟨(getRep reps a.1).1, hpa1⟩, ⟨(getRep reps a.1).2, hpa2⟩)
    unfold k4OrbitList at he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with ((rfl | h2) | h3) | h4
    · simp
    · split_ifs at h2
      · simp at h2; rcases h2 with rfl
        exact hx_S pa
      · simp at h2
    · split_ifs at h3
      · simp at h3; rcases h3 with rfl
        have hr_eq : (⟨(gPair g (getRep reps a.1)).1, he1⟩, ⟨(gPair g (getRep reps a.1)).2, he2⟩) =
            (P.flip pa.1, P.flip pa.2) := by ext <;> simp [gPair, P.hflip_eq, pa]
        rw [hr_eq, hx_G pa]; simp [pairSgnInt, P.hsgn_eq, pa]
      · simp at h3
    · split_ifs at h4
      · simp at h4; rcases h4 with rfl
        have hr_eq : (⟨(jPair g (getRep reps a.1)).1, he1⟩, ⟨(jPair g (getRep reps a.1)).2, he2⟩) =
            (P.flip pa.2, P.flip pa.1) := by ext <;> simp [jPair, P.hflip_eq, pa]
        rw [hr_eq, hx_J pa]; simp [pairSgnInt, P.hsgn_eq, pa]
      · simp at h4

/-! ## Section 4: One-Call `WSymmBlockMPSCert` (`r_neg = 6`, OpenAI `χ = 26, D = 0, L₀ = 48`) -/

/-- One Cholesky-Gershgorin block certificate (for both `+` and `-` sides, optionally deflated). -/
structure CholBlockCert where
  reps : Array (ℕ × ℕ)
  sc_p_num : ℤ
  sc_p_den : ℤ
  sc_m_num : ℤ
  sc_m_den : ℤ
  L_p : Array (Array ℤ)
  L_m : Array (Array ℤ)

/-- One positive-vector block certificate (`O(d^2)`). -/
structure PosVecBlockCert where
  reps : Array (ℕ × ℕ)
  u_vec : Array ℤ

/-- Complete pure-integer `W`-symmetric symmetry-block MPS certificate with `r_neg = 6`
(1 positive singlet in `Δ=0, K4++` + 2 negative triplets: triplet #1 `μt1` in `K4+-` & `Δ=±2, J-`,
and triplet #2 `μt2` in `K4--` & `Δ=±2, J+`). -/
structure WSymmBlockMPSCert where
  geom : WSymmGeom
  L₀ : ℕ
  D_num : ℤ
  a_num : ℤ
  c_den : ℤ
  p_arr : Array ℤ
  m2n_arr : Array (Array ℤ)
  CB_num : ℤ
  CB_den : ℤ
  q_num : ℤ
  q_den : ℤ
  μ0_num : ℤ
  μ0_den : ℤ
  μt1_num : ℤ
  μt1_den : ℤ
  μt2_num : ℤ
  μt2_den : ℤ
  ε0_num : ℤ
  ε0_den : ℤ
  εt_num : ℤ
  εt_den : ℤ
  b0_num : ℤ
  b0_den : ℤ
  b0eff_num : ℤ
  b0eff_den : ℤ
  bt_num : ℤ
  bt_den : ℤ
  normBv0_num : ℤ
  normBv0_den : ℤ
  F2_num : ℤ
  F2_den : ℤ
  -- 5 compact orbit-representative eigenvectors (`v0` singlet + `v1, v2` triplet #1 + `v4, v5` triplet #2;
  -- `v3 = Σ v2` and `v6 = Σ v5` follow by `Σ`-mirroring!)
  v0_blk : Array ℤ
  v1_blk : Array ℤ
  v2_blk : Array ℤ
  v4_blk : Array ℤ
  v5_blk : Array ℤ
  -- Precomputed `3 × 3` matrix products `P_arr[s][t] = A_s * A_t` and expanded action matrices
  P_arr : Array (Array (Array (Array ℤ)))
  V0 : Array (Array ℤ)
  V1 : Array (Array ℤ)
  V2 : Array (Array ℤ)
  V4 : Array (Array ℤ)
  V5 : Array (Array ℤ)
  TV0 : Array (Array ℤ)
  TV1 : Array (Array ℤ)
  TV2 : Array (Array ℤ)
  TV4 : Array (Array ℤ)
  TV5 : Array (Array ℤ)
  BV0 : Array (Array ℤ)
  BV1 : Array (Array ℤ)
  BV2 : Array (Array ℤ)
  BV4 : Array (Array ℤ)
  BV5 : Array (Array ℤ)
  -- 6 Cholesky blocks + 3 Positive-vector blocks (covering all 11 nonnegative-`Δ` sectors!)
  blk_0_pp : CholBlockCert     -- Δ = 0, K4++ (deflated by v0)
  blk_0_pm : CholBlockCert     -- Δ = 0, K4+- (deflated by v1, μt1)
  blk_0_mp : PosVecBlockCert   -- Δ = 0, K4-+ (undeflated)
  blk_0_mm : CholBlockCert     -- Δ = 0, K4-- (deflated by v4, μt2)
  blk_2_p  : CholBlockCert     -- Δ = +2, J+1 (deflated by v5, μt2)
  blk_2_m  : CholBlockCert     -- Δ = +2, J-1 (deflated by v2, μt1)
  blk_4_p  : CholBlockCert     -- Δ = +4, J+1 (undeflated signed Cholesky!)
  blk_4_m  : PosVecBlockCert   -- Δ = +4, J-1 (undeflated)
  blk_6_raw : PosVecBlockCert  -- Δ ≥ +6, raw (undeflated)

/-- Stage 1: scalar positivity & geometry checks for `WSymmBlockMPSCert`. -/
def checkWSymmHeader (c : WSymmBlockMPSCert) : Bool :=
  decide (4 ≤ c.L₀) &&
  decide (0 < c.c_den) && decide (0 < c.q_den) && decide (0 < c.q_num) &&
  decide (0 < c.μ0_den) && decide (0 < c.μt1_den) && decide (0 < c.μt2_den) &&
  decide (0 < c.ε0_den) && decide (0 ≤ c.ε0_num) &&
  decide (0 < c.εt_den) && decide (0 ≤ c.εt_num) &&
  decide (0 < c.b0_den) && decide (0 < c.b0_num) &&
  decide (0 < c.b0eff_den) && decide (0 < c.b0eff_num) &&
  decide (0 < c.bt_den) && decide (0 ≤ c.bt_num) &&
  decide (0 < c.normBv0_den) && decide (0 ≤ c.normBv0_num) &&
  decide (0 < c.F2_den) && decide (0 ≤ c.F2_num) &&
  decide (c.q_num * c.μ0_den < c.μ0_num * c.q_den) &&
  decide (c.μt1_num * c.μt2_den ≤ c.μt2_num * c.μt1_den) &&
  decide (c.μt2_num * c.q_den < -c.q_num * c.μt2_den) &&
  decide (c.ε0_num * c.μ0_den * c.q_den < (c.μ0_num * c.q_den - c.q_num * c.μ0_den) * c.ε0_den) &&
  decide (c.εt_num * c.μt2_den * c.q_den < (-c.μt2_num * c.q_den - c.q_num * c.μt2_den) * c.εt_den) &&
  checkWSymmGeom c.geom

/-- Weighted inner product `∑_{i,j} w_i w_j X_{ij} Y_{ij}` in `ℤ`. -/
def wDot2 (χ : ℕ) (w_arr : Array ℤ) (X Y : Array (Array ℤ)) : ℤ :=
  sumIntBelow χ fun i =>
    let wi := get1 w_arr i
    sumIntBelow χ fun j => wi * get1 w_arr j * get2 X i j * get2 Y i j

/-- Weighted squared residual `∑_{i,j} w_i w_j (μ_den * TV_{ij} - μ_num * V_{ij})^2` in `ℤ`. -/
def wResSq2 (χ : ℕ) (w_arr : Array ℤ) (TV V : Array (Array ℤ)) (μ_num μ_den : ℤ) : ℤ :=
  sumIntBelow χ fun i =>
    let wi := get1 w_arr i
    sumIntBelow χ fun j =>
      let r := μ_den * get2 TV i j - μ_num * get2 V i j
      wi * get1 w_arr j * r * r

/-- Pure-kernel `O(χ^2)` verifier that `v_S p = √(w2 p) V_p` is an eigenfunction of `Σ` (`τS`) and `G_S` (`τG`). -/
def checkVecSymmK4 (g : WSymmGeom) (τS τG : ℤ) (V : Array (Array ℤ)) : Bool :=
  allBelow g.χ fun i =>
    let fi := getNat g.flip_arr i
    let hi := get1 g.h_arr i
    allBelow g.χ fun j =>
      let fj := getNat g.flip_arr j
      let hj := get1 g.h_arr j
      let vij := get2 V i j
      let s := hi + hj + 1
      let rhs := τG * pairSgnInt g (i, j) * vij
      decide (get2 V j i == τS * vij) &&
      (if 0 ≤ s then
        decide (get2 V fi fj == pow2Int (Int.toNat s) * rhs)
       else
        decide (pow2Int (Int.toNat (-s)) * get2 V fi fj == rhs))

/-- Pure-kernel `O(χ^2)` verifier that `v_S p = √(w2 p) V_p` is an eigenfunction of `J_S` (`τJ`). -/
def checkVecSymmJ (g : WSymmGeom) (τJ : ℤ) (V : Array (Array ℤ)) : Bool :=
  allBelow g.χ fun i =>
    let fi := getNat g.flip_arr i
    let hi := get1 g.h_arr i
    allBelow g.χ fun j =>
      let fj := getNat g.flip_arr j
      let hj := get1 g.h_arr j
      let vij := get2 V i j
      let s := hi + hj + 1
      let rhs := τJ * pairSgnInt g (i, j) * vij
      if 0 ≤ s then
        decide (get2 V fj fi == pow2Int (Int.toNat s) * rhs)
      else
        decide (pow2Int (Int.toNat (-s)) * get2 V fj fi == rhs)

/-- Soundness of `checkVecSymmK4`: `v_S p = √(w2 p) V_p / c` is a `(Σ=τS, G_S=τG)` eigenfunction! -/
lemma vecSymmK4_sound {g : WSymmGeom} (P : WSymmGeomProps g) {τS τG : ℤ} {V : Array (Array ℤ)}
    (hchk : checkVecSymmK4 g τS τG V = true) (c_norm : ℝ) :
    let v : Fin g.χ × Fin g.χ → ℝ := fun p =>
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V p / c_norm
    (∀ p : Fin g.χ × Fin g.χ, v (p.2, p.1) = (τS : ℝ) * v p) ∧
    (∀ p : Fin g.χ × Fin g.χ, v (P.flip p.1, P.flip p.2) = (τG : ℝ) * (P.sgn p.1 * P.sgn p.2) * v p) := by
  intro v
  constructor
  · intro p
    have h := allBelow_eq_true.mp (allBelow_eq_true.mp hchk p.1) p.2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have h1 : (get2 V p.2.1 p.1.1 : ℝ) = (τS : ℝ) * (get2 V p.1.1 p.2.1 : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) h.1
      simpa only [Int.cast_mul] using this
    simp only [v, vecOfMat2, mul_comm (P.w p.2), h1]; ring
  · intro p
    have h := allBelow_eq_true.mp (allBelow_eq_true.mp hchk p.1) p.2
    simp only [Bool.and_eq_true] at h
    have h2 := h.2
    have hpow : ((τG : ℝ) * (P.sgn p.1 * P.sgn p.2) * vecOfMat2 g.χ V p) *
        (2 : ℝ) ^ (P.h p.1 + P.h p.2 + 1) = vecOfMat2 g.χ V (P.flip p.1, P.flip p.2) := by
      refine zpow_two_of_int_check (fun hs => ?_) (fun hs => ?_)
      · have hs' : 0 ≤ get1 g.h_arr p.1.1 + get1 g.h_arr p.2.1 + 1 := by
          simpa [P.hh_eq] using hs
        rw [if_pos hs'] at h2
        simp only [decide_eq_true_eq, beq_iff_eq] at h2
        have hr := congrArg (fun z : ℤ => (z : ℝ)) h2
        simp only [pow2Int, pairSgnInt, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← P.hsgn_eq,
          ← P.hh_eq, ← P.hflip_eq] at hr
        simp only [vecOfMat2]
        linarith only [hr]
      · have hs' : ¬(0 ≤ get1 g.h_arr p.1.1 + get1 g.h_arr p.2.1 + 1) := by
          simpa [P.hh_eq] using hs
        rw [if_neg hs'] at h2
        simp only [decide_eq_true_eq, beq_iff_eq] at h2
        have hr := congrArg (fun z : ℤ => (z : ℝ)) h2
        simp only [pow2Int, pairSgnInt, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← P.hsgn_eq,
          ← P.hh_eq, ← P.hflip_eq] at hr
        simp only [vecOfMat2]
        linarith only [hr]
    have hw := (w2_flip_identities P p).2
    have h32 : (2 : ℝ) ^ (P.h p.1 + P.h p.2 + 6) = 32 * (2 : ℝ) ^ (P.h p.1 + P.h p.2 + 1) := by
      have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℤ) := by norm_num
      rw [this, ← zpow_add₀ (by norm_num)]; congr 1; ring
    have hw1 : Real.sqrt (P.w (P.flip p.1) * P.w (P.flip p.2)) * (2 : ℝ) ^ (P.h p.1 + P.h p.2 + 1) =
        Real.sqrt (P.w p.1 * P.w p.2) := by
      rw [h32] at hw; linarith only [hw]
    simp only [v]
    rw [← hpow]
    have hmul : Real.sqrt (P.w (P.flip p.1) * P.w (P.flip p.2)) *
        ((τG : ℝ) * (P.sgn p.1 * P.sgn p.2) * vecOfMat2 g.χ V p * (2 : ℝ) ^ (P.h p.1 + P.h p.2 + 1)) =
        (τG : ℝ) * (P.sgn p.1 * P.sgn p.2) * (Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V p) := by
      linear_combination (τG : ℝ) * (P.sgn p.1 * P.sgn p.2) * vecOfMat2 g.χ V p * hw1
    rw [hmul]; ring

/-- Soundness of `checkVecSymmJ`: `v_S p = √(w2 p) V_p / c` is a `J_S = τJ` eigenfunction! -/
lemma vecSymmJ_sound {g : WSymmGeom} (P : WSymmGeomProps g) {τJ : ℤ} {V : Array (Array ℤ)}
    (hchk : checkVecSymmJ g τJ V = true) (c_norm : ℝ) :
    let v : Fin g.χ × Fin g.χ → ℝ := fun p =>
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V p / c_norm
    ∀ p : Fin g.χ × Fin g.χ, v (P.flip p.2, P.flip p.1) = (τJ : ℝ) * (P.sgn p.1 * P.sgn p.2) * v p := by
  intro v p
  have h2 := allBelow_eq_true.mp (allBelow_eq_true.mp hchk p.1) p.2
  have hpow : ((τJ : ℝ) * (P.sgn p.1 * P.sgn p.2) * vecOfMat2 g.χ V p) *
      (2 : ℝ) ^ (P.h p.1 + P.h p.2 + 1) = vecOfMat2 g.χ V (P.flip p.2, P.flip p.1) := by
    refine zpow_two_of_int_check (fun hs => ?_) (fun hs => ?_)
    · have hs' : 0 ≤ get1 g.h_arr p.1.1 + get1 g.h_arr p.2.1 + 1 := by
        simpa [P.hh_eq] using hs
      rw [if_pos hs'] at h2
      simp only [decide_eq_true_eq, beq_iff_eq] at h2
      have hr := congrArg (fun z : ℤ => (z : ℝ)) h2
      simp only [pow2Int, pairSgnInt, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← P.hsgn_eq,
        ← P.hh_eq, ← P.hflip_eq] at hr
      simp only [vecOfMat2]
      linarith only [hr]
    · have hs' : ¬(0 ≤ get1 g.h_arr p.1.1 + get1 g.h_arr p.2.1 + 1) := by
        simpa [P.hh_eq] using hs
      rw [if_neg hs'] at h2
      simp only [decide_eq_true_eq, beq_iff_eq] at h2
      have hr := congrArg (fun z : ℤ => (z : ℝ)) h2
      simp only [pow2Int, pairSgnInt, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← P.hsgn_eq,
        ← P.hh_eq, ← P.hflip_eq] at hr
      simp only [vecOfMat2]
      linarith only [hr]
  have hw := (w2_flip_identities P p).2
  have h32 : (2 : ℝ) ^ (P.h p.1 + P.h p.2 + 6) = 32 * (2 : ℝ) ^ (P.h p.1 + P.h p.2 + 1) := by
    have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℤ) := by norm_num
    rw [this, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hw1 : Real.sqrt (P.w (P.flip p.1) * P.w (P.flip p.2)) * (2 : ℝ) ^ (P.h p.1 + P.h p.2 + 1) =
      Real.sqrt (P.w p.1 * P.w p.2) := by
    rw [h32] at hw; linarith only [hw]
  simp only [v, mul_comm (P.w (P.flip p.2))]
  rw [← hpow]
  have hmul : Real.sqrt (P.w (P.flip p.1) * P.w (P.flip p.2)) *
      ((τJ : ℝ) * (P.sgn p.1 * P.sgn p.2) * vecOfMat2 g.χ V p * (2 : ℝ) ^ (P.h p.1 + P.h p.2 + 1)) =
      (τJ : ℝ) * (P.sgn p.1 * P.sgn p.2) * (Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V p) := by
    linear_combination (τJ : ℝ) * (P.sgn p.1 * P.sgn p.2) * vecOfMat2 g.χ V p * hw1
  rw [hmul]; ring

/-- Stage 2a: verify precomputed `P_arr = A_s A_t`, `V0..V5 = expandOrbVec32 ...`,
`TV0..TV5 = Tᵀ V`, and `BV0..BV5 = 2 c_den Bᵀ V` entrywise (eliminates `Array.ofFn` recomputation!). -/
def checkWSymmMatEqs (c : WSymmBlockMPSCert) : Bool :=
  let g := c.geom
  let χ := g.χ
  checkProdArr χ g.A c.P_arr &&
  checkEqArr2 χ c.V0 (expandOrbVec32Entry g (k4OrbitList g 1 1) c.blk_0_pp.reps c.v0_blk) &&
  checkEqArr2 χ c.V1 (expandOrbVec32Entry g (k4OrbitList g 1 (-1)) c.blk_0_pm.reps c.v1_blk) &&
  checkEqArr2 χ c.V2 (expandOrbVec32Entry g (jOrbitList g (-1)) c.blk_2_m.reps c.v2_blk) &&
  checkEqArr2 χ c.V4 (expandOrbVec32Entry g (k4OrbitList g (-1) (-1)) c.blk_0_mm.reps c.v4_blk) &&
  checkEqArr2 χ c.V5 (expandOrbVec32Entry g (jOrbitList g 1) c.blk_2_p.reps c.v5_blk) &&
  checkEqArr2 χ c.TV0 (applyTTransEntry χ g.A c.V0) &&
  checkEqArr2 χ c.TV1 (applyTTransEntry χ g.A c.V1) &&
  checkEqArr2 χ c.TV2 (applyTTransEntry χ g.A c.V2) &&
  checkEqArr2 χ c.TV4 (applyTTransEntry χ g.A c.V4) &&
  checkEqArr2 χ c.TV5 (applyTTransEntry χ g.A c.V5) &&
  checkEqArr2 χ c.BV0 (applyBTransFromPEntry χ c.P_arr c.D_num c.a_num c.c_den c.V0) &&
  checkEqArr2 χ c.BV1 (applyBTransFromPEntry χ c.P_arr c.D_num c.a_num c.c_den c.V1) &&
  checkEqArr2 χ c.BV2 (applyBTransFromPEntry χ c.P_arr c.D_num c.a_num c.c_den c.V2) &&
  checkEqArr2 χ c.BV4 (applyBTransFromPEntry χ c.P_arr c.D_num c.a_num c.c_den c.V4) &&
  checkEqArr2 χ c.BV5 (applyBTransFromPEntry χ c.P_arr c.D_num c.a_num c.c_den c.V5)

/-- Stage 2b: exact `O(χ^2)` checks on pre-verified `V0..BV5` + rational perturbation & envelope checks! -/
def checkWSymmEigs (c : WSymmBlockMPSCert) : Bool :=
  let g := c.geom
  let χ := g.χ
  forceInt (wDot2 χ g.w_arr c.V0 c.V0) fun N0 =>
  forceInt (wDot2 χ g.w_arr c.V1 c.V1) fun N1 =>
  forceInt (wDot2 χ g.w_arr c.V2 c.V2) fun N2 =>
  forceInt (wDot2 χ g.w_arr c.V4 c.V4) fun N4 =>
  forceInt (wDot2 χ g.w_arr c.V5 c.V5) fun N5 =>
  let rayT0 := wDot2 χ g.w_arr c.V0 c.TV0
  let res0 := wResSq2 χ g.w_arr c.TV0 c.V0 c.μ0_num c.μ0_den
  let res1 := wResSq2 χ g.w_arr c.TV1 c.V1 c.μt1_num c.μt1_den
  let res2 := wResSq2 χ g.w_arr c.TV2 c.V2 c.μt1_num c.μt1_den
  let res4 := wResSq2 χ g.w_arr c.TV4 c.V4 c.μt2_num c.μt2_den
  let res5 := wResSq2 χ g.w_arr c.TV5 c.V5 c.μt2_num c.μt2_den
  let rayB0 := wDot2 χ g.w_arr c.V0 c.BV0
  let rayB1 := wDot2 χ g.w_arr c.V1 c.BV1
  let rayB2 := wDot2 χ g.w_arr c.V2 c.BV2
  let rayB4 := wDot2 χ g.w_arr c.V4 c.BV4
  let rayB5 := wDot2 χ g.w_arr c.V5 c.BV5
  let normBv0Sq := wDot2 χ g.w_arr c.BV0 c.BV0
  -- Rational perturbation & envelope inequalities
  let qQ : ℚ := (c.q_num : ℚ) / (c.q_den : ℚ)
  let μ0Q : ℚ := (c.μ0_num : ℚ) / (c.μ0_den : ℚ)
  let μt2Q : ℚ := (c.μt2_num : ℚ) / (c.μt2_den : ℚ)
  let ε0Q : ℚ := (c.ε0_num : ℚ) / (c.ε0_den : ℚ)
  let εtQ : ℚ := (c.εt_num : ℚ) / (c.εt_den : ℚ)
  let b0Q : ℚ := (c.b0_num : ℚ) / (c.b0_den : ℚ)
  let b0eQ : ℚ := (c.b0eff_num : ℚ) / (c.b0eff_den : ℚ)
  let btQ : ℚ := (c.bt_num : ℚ) / (c.bt_den : ℚ)
  let nBvQ : ℚ := (c.normBv0_num : ℚ) / (c.normBv0_den : ℚ)
  let CBQ : ℚ := (c.CB_num : ℚ) / (c.CB_den : ℚ)
  let F2Q : ℚ := (c.F2_num : ℚ) / (c.F2_den : ℚ)
  let δ0Q : ℚ := ε0Q / (μ0Q - qQ)
  let δtQ : ℚ := εtQ / ((-μt2Q) - εtQ - qQ)
  let trT2 : ℚ := (traceT2Int χ g.A : ℚ)
  let resTotQ : ℚ :=
    (res1 : ℚ) / ((N1 : ℚ) * (c.μt1_den : ℚ) ^ 2) +
    2 * ((res2 : ℚ) / ((N2 : ℚ) * (c.μt1_den : ℚ) ^ 2)) +
    (res4 : ℚ) / ((N4 : ℚ) * (c.μt2_den : ℚ) ^ 2) +
    2 * ((res5 : ℚ) / ((N5 : ℚ) * (c.μt2_den : ℚ) ^ 2))
  decide (0 < N0) && decide (0 < N1) && decide (0 < N2) && decide (0 < N4) && decide (0 < N5) &&
  checkVecSymmK4 g 1 1 c.V0 && checkVecSymmK4 g 1 (-1) c.V1 && checkVecSymmJ g (-1) c.V2 &&
  checkVecSymmK4 g (-1) (-1) c.V4 && checkVecSymmJ g 1 c.V5 &&
  decide (c.μ0_num * N0 ≤ c.μ0_den * rayT0) &&
  decide (res0 * c.ε0_den * c.ε0_den ≤ c.ε0_num * c.ε0_num * N0 * c.μ0_den * c.μ0_den) &&
  decide (resTotQ ≤ εtQ ^ 2) &&
  decide (rayB0 * c.b0_den ≤ -c.b0_num * (2 * c.c_den) * N0) &&
  decide (rayB1 * c.bt_den ≤ -c.bt_num * (2 * c.c_den) * N1) &&
  decide (rayB2 * c.bt_den ≤ -c.bt_num * (2 * c.c_den) * N2) &&
  decide (rayB4 * c.bt_den ≤ -c.bt_num * (2 * c.c_den) * N4) &&
  decide (rayB5 * c.bt_den ≤ -c.bt_num * (2 * c.c_den) * N5) &&
  decide (normBv0Sq * c.normBv0_den * c.normBv0_den ≤
    c.normBv0_num * c.normBv0_num * (4 * c.c_den * c.c_den) * N0) &&
  decide (2 * δ0Q * nBvQ + δ0Q ^ 2 * (CBQ + b0Q) ≤ b0Q - b0eQ) &&
  decide ((1 - δtQ ^ 2) * (-btQ) + (2 * δtQ + δtQ ^ 2) * CBQ ≤ 0) &&
  decide (trT2 - μ0Q ^ 2 - 6 * ((-μt2Q) - εtQ) ^ 2 ≤ F2Q) &&
  decide (CBQ * F2Q * qQ ^ (c.L₀ - 4) ≤ b0eQ * μ0Q ^ (c.L₀ - 2))

/-- Stage 3: verify all 9 symmetry-block certificates covering all 11 nonnegative-`Δ` sectors! -/
def checkWSymmBlocks (c : WSymmBlockMPSCert) : Bool :=
  let g := c.geom
  let jPred := fun (dh τ : ℤ) (p : ℕ × ℕ) =>
    decide (get1 g.h_arr p.1 - get1 g.h_arr p.2 == dh) &&
    decide (jPair g p != p || τ * pairSgnInt g p == 1)
  let rawPred := fun (p : ℕ × ℕ) => decide (3 ≤ get1 g.h_arr p.1 - get1 g.h_arr p.2)
  let chkChol := fun (pred : ℕ × ℕ → Bool) (orbFn : ℕ × ℕ → List ((ℕ × ℕ) × ℤ × Bool))
      (blk : CholBlockCert) (hasDefl : Bool) (v_blk : Array ℤ) (μn μd : ℤ) =>
    checkOrbitCoverage g.χ pred orbFn blk.reps &&
    checkBlockCholPair blk.reps.size (orbW g orbFn blk.reps) (orbM g orbFn blk.reps)
      hasDefl v_blk μn μd c.q_num c.q_den blk.sc_p_num blk.sc_p_den blk.sc_m_num blk.sc_m_den blk.L_p blk.L_m
  let chkPos := fun (pred : ℕ × ℕ → Bool) (orbFn : ℕ × ℕ → List ((ℕ × ℕ) × ℤ × Bool))
      (blk : PosVecBlockCert) =>
    checkOrbitCoverage g.χ pred orbFn blk.reps &&
    checkPosVecFn blk.reps.size (orbM g orbFn blk.reps) (orbW g orbFn blk.reps) blk.u_vec c.q_num c.q_den
  chkChol (k4Pred g 1 1) (k4OrbitList g 1 1) c.blk_0_pp true c.v0_blk c.μ0_num c.μ0_den &&
  chkChol (k4Pred g 1 (-1)) (k4OrbitList g 1 (-1)) c.blk_0_pm true c.v1_blk c.μt1_num c.μt1_den &&
  chkPos  (k4Pred g (-1) 1) (k4OrbitList g (-1) 1) c.blk_0_mp &&
  chkChol (k4Pred g (-1) (-1)) (k4OrbitList g (-1) (-1)) c.blk_0_mm true c.v4_blk c.μt2_num c.μt2_den &&
  chkChol (jPred 1 1) (jOrbitList g 1) c.blk_2_p true c.v5_blk c.μt2_num c.μt2_den &&
  chkChol (jPred 1 (-1)) (jOrbitList g (-1)) c.blk_2_m true c.v2_blk c.μt1_num c.μt1_den &&
  chkChol (jPred 2 1) (jOrbitList g 1) c.blk_4_p false #[] 0 1 &&
  chkPos  (jPred 2 (-1)) (jOrbitList g (-1)) c.blk_4_m &&
  chkPos  rawPred (fun p => [(p, 1, false)]) c.blk_6_raw

/-- Master pure-kernel verifier for `WSymmBlockMPSCert`. -/
def checkWSymmBlockMPSCert (c : WSymmBlockMPSCert) : Bool :=
  checkWSymmHeader c &&
  checkCBFactorized c.geom.χ c.geom.A c.D_num c.a_num c.c_den c.p_arr c.m2n_arr c.CB_num c.CB_den &&
  checkWSymmMatEqs c &&
  checkWSymmEigs c &&
  checkWSymmBlocks c

lemma checkWSymmBlockMPSCert_L0_ge_4 {c : WSymmBlockMPSCert} (hchk : checkWSymmBlockMPSCert c = true) :
    4 ≤ c.L₀ := by
  unfold checkWSymmBlockMPSCert checkWSymmHeader at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  tauto

/-- Helper: `S`-action and `B_S`-action on a weighted vector `v_S p = √(w2 p) * v_raw p`. -/
lemma simOfW_mulVec_of_weighted {χ : ℕ} (w : Fin χ → ℝ) (hw : ∀ i, 0 < w i)
    (M : Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ)
    (hW : ∀ p q, M p q * (w q.1 * w q.2) = (w p.1 * w p.2) * M q p)
    (v_raw : Fin χ × Fin χ → ℝ) :
    (simOfW (fun r => w r.1 * w r.2) M).mulVec (fun p => Real.sqrt (w p.1 * w p.2) * v_raw p) =
      fun p => Real.sqrt (w p.1 * w p.2) * (Mᵀ.mulVec v_raw p) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, simOfW, Matrix.of_apply, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hsp : 0 < Real.sqrt (w p.1 * w p.2) := Real.sqrt_pos.mpr (mul_pos (hw p.1) (hw p.2))
  have hsq_p : Real.sqrt (w p.1 * w p.2) ^ 2 = w p.1 * w p.2 := Real.sq_sqrt (mul_pos (hw p.1) (hw p.2)).le
  have hsq_q : Real.sqrt (w q.1 * w q.2) ^ 2 = w q.1 * w q.2 := Real.sq_sqrt (mul_pos (hw q.1) (hw q.2)).le
  have h1 := hW p q
  field_simp [hsp.ne']
  rw [hsq_q, hsq_p]
  linear_combination v_raw q * h1

lemma wDot2_cast_real {g : WSymmGeom} (P : WSymmGeomProps g) (X Y : Array (Array ℤ)) :
    ((wDot2 g.χ g.w_arr X Y : ℤ) : ℝ) =
      dotProduct (fun p : Fin g.χ × Fin g.χ => Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ X p)
                 (fun p : Fin g.χ × Fin g.χ => Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ Y p) := by
  unfold wDot2
  simp only [dotProduct, Fintype.sum_prod_type, vecOfMat2]
  rw [sumIntBelow_cast_real]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sumIntBelow_cast_real]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsq : Real.sqrt (P.w i * P.w j) * Real.sqrt (P.w i * P.w j) = P.w i * P.w j :=
    Real.mul_self_sqrt (mul_pos (P.hw_pos i) (P.hw_pos j)).le
  simp only [Int.cast_mul, ← P.hw_eq]
  linear_combination -(get2 X i.1 j.1 : ℝ) * (get2 Y i.1 j.1 : ℝ) * hsq

lemma wResSq2_cast_real {g : WSymmGeom} (P : WSymmGeomProps g) (TV V : Array (Array ℤ)) (μn μd : ℤ) :
    ((wResSq2 g.χ g.w_arr TV V μn μd : ℤ) : ℝ) =
      dotProduct (fun p : Fin g.χ × Fin g.χ =>
          Real.sqrt (P.w p.1 * P.w p.2) * ((μd : ℝ) * vecOfMat2 g.χ TV p - (μn : ℝ) * vecOfMat2 g.χ V p))
        (fun p : Fin g.χ × Fin g.χ =>
          Real.sqrt (P.w p.1 * P.w p.2) * ((μd : ℝ) * vecOfMat2 g.χ TV p - (μn : ℝ) * vecOfMat2 g.χ V p)) := by
  unfold wResSq2
  simp only [dotProduct, Fintype.sum_prod_type, vecOfMat2]
  rw [sumIntBelow_cast_real]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sumIntBelow_cast_real]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsq : Real.sqrt (P.w i * P.w j) * Real.sqrt (P.w i * P.w j) = P.w i * P.w j :=
    Real.mul_self_sqrt (mul_pos (P.hw_pos i) (P.hw_pos j)).le
  simp only [Int.cast_mul, Int.cast_sub, ← P.hw_eq]
  linear_combination -((μd : ℝ) * (get2 TV i.1 j.1 : ℝ) - (μn : ℝ) * (get2 V i.1 j.1 : ℝ)) ^ 2 * hsq

/-- Tiny algebraic helper cancelling the `32^2 = 1024` scaling between `v32_S / √N` and block `v_blk`. -/
lemma defl_sq_eq_ratio {ι : Type*} [Fintype ι] {v32 x : ι → ℝ} {N_int : ℤ} {num_r N_r : ℝ}
    (hN_pos : (0 : ℝ) < (N_int : ℝ))
    (hN_eq : dotProduct v32 v32 = (N_int : ℝ))
    (hv_norm : dotProduct v32 v32 = 1024 * N_r)
    (hv_dot : dotProduct v32 x = 32 * num_r) :
    (dotProduct (fun p => v32 p / Real.sqrt (N_int : ℝ)) x) ^ 2 = num_r ^ 2 / N_r := by
  have hNr_pos : 0 < N_r := by linarith
  have h1 : dotProduct (fun p => v32 p / Real.sqrt (N_int : ℝ)) x =
      dotProduct v32 x / Real.sqrt (N_int : ℝ) := by
    simp only [dotProduct, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [h1, div_pow, Real.sq_sqrt hN_pos.le, hv_dot, ← hN_eq, hv_norm]
  have hNr_ne : N_r ≠ 0 := hNr_pos.ne'
  field_simp [hNr_ne]
  ring

/-- Tiny opaque wrapper for a deflated `K4` Cholesky block (prevents `whnf` from unfolding `expandOrbVec32`). -/
lemma k4_chol_defl_bound {g : WSymmGeom} (P : WSymmGeomProps g)
    {τS τG : ℤ} (hτS : τS = 1 ∨ τS = -1) (hτG : τG = 1 ∨ τG = -1)
    {blk : CholBlockCert} {v_blk : Array ℤ} {μ_num μ_den q_num q_den : ℤ}
    (hcov : checkOrbitCoverage g.χ (k4Pred g τS τG) (k4OrbitList g τS τG) blk.reps = true)
    (hchol : checkBlockCholPair blk.reps.size (orbW g (k4OrbitList g τS τG) blk.reps)
      (orbM g (k4OrbitList g τS τG) blk.reps) true v_blk μ_num μ_den q_num q_den
      blk.sc_p_num blk.sc_p_den blk.sc_m_num blk.sc_m_den blk.L_p blk.L_m = true)
    (V : Array (Array ℤ))
    (hV : vecOfMat2 g.χ V = vecOfMat2 g.χ (expandOrbVec32 g (k4OrbitList g τS τG) blk.reps v_blk))
    (hN_pos : 0 < wDot2 g.χ g.w_arr V V)
    (x : Fin g.χ × Fin g.χ → ℝ)
    (hx_h : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 ≠ P.h p.2 → x p = 0)
    (hx_S : ∀ p : Fin g.χ × Fin g.χ, x (p.2, p.1) = (τS : ℝ) * x p)
    (hx_G : ∀ p : Fin g.χ × Fin g.χ, x (P.flip p.1, P.flip p.2) = (τG : ℝ) * (P.sgn p.1 * P.sgn p.2) * x p) :
    let S := simOfW (fun p => P.w p.1 * P.w p.2) (T_mps (matAOfArr g.χ g.A))
    let v_u : Fin g.χ × Fin g.χ → ℝ := fun p =>
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V p / Real.sqrt (wDot2 g.χ g.w_arr V V : ℝ)
    |dotProduct x (S.mulVec x) - ((μ_num : ℝ) / (μ_den : ℝ)) * (dotProduct v_u x) ^ 2| ≤
      ((q_num : ℝ) / (q_den : ℝ)) * dotProduct x x := by
  intro S v_u
  have hblk := k4Block_quad_eq P hτS hτG hcov
  have hx := hblk.2 x hx_h hx_S hx_G
  have hv := hx.2.2 v_blk
  have hN_r : (0 : ℝ) < (wDot2 g.χ g.w_arr V V : ℝ) := Int.cast_pos.mpr hN_pos
  have hv1 : dotProduct (fun p => Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V p)
      (fun p => Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V p) =
      1024 * ∑ a : Fin blk.reps.size, (orbW g (k4OrbitList g τS τG) blk.reps a.1 : ℝ) * (get1 v_blk a.1 : ℝ) ^ 2 := by
    rw [hV]; exact hv.1
  have hv2 : dotProduct (fun p => Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V p) x =
      32 * ∑ a : Fin blk.reps.size, (orbW g (k4OrbitList g τS τG) blk.reps a.1 : ℝ) * (get1 v_blk a.1 : ℝ) *
        (let pa := getRep blk.reps a.1; if h : pa.1 < g.χ ∧ pa.2 < g.χ then
          x (⟨pa.1, h.1⟩, ⟨pa.2, h.2⟩) / Real.sqrt (P.w ⟨pa.1, h.1⟩ * P.w ⟨pa.2, h.2⟩) else 0) := by
    rw [hV]; exact hv.2
  have hdefl := defl_sq_eq_ratio hN_r (wDot2_cast_real P V V).symm hv1 hv2
  have hq := quad_le_of_checkBlockCholPair hchol _ hblk.1 (fun _ _ => rfl)
    (fun a : Fin blk.reps.size => let pa := getRep blk.reps a.1
      if h : pa.1 < g.χ ∧ pa.2 < g.χ then
        x (⟨pa.1, h.1⟩, ⟨pa.2, h.2⟩) / Real.sqrt (P.w ⟨pa.1, h.1⟩ * P.w ⟨pa.2, h.2⟩) else 0)
  simp only [↓reduceIte] at hq
  rw [hx.1, hx.2.1]
  have hvu : (dotProduct v_u x) ^ 2 =
      (∑ a : Fin blk.reps.size, (orbW g (k4OrbitList g τS τG) blk.reps a.1 : ℝ) * (get1 v_blk a.1 : ℝ) *
        (let pa := getRep blk.reps a.1; if h : pa.1 < g.χ ∧ pa.2 < g.χ then
          x (⟨pa.1, h.1⟩, ⟨pa.2, h.2⟩) / Real.sqrt (P.w ⟨pa.1, h.1⟩ * P.w ⟨pa.2, h.2⟩) else 0)) ^ 2 /
      ∑ a : Fin blk.reps.size, (orbW g (k4OrbitList g τS τG) blk.reps a.1 : ℝ) * (get1 v_blk a.1 : ℝ) ^ 2 := hdefl
  rw [hvu, ← mul_div_assoc]; exact hq

/-- Tiny opaque wrapper for a deflated `J` Cholesky block (prevents `whnf` from unfolding `expandOrbVec32`). -/
lemma j_chol_defl_bound {g : WSymmGeom} (P : WSymmGeomProps g)
    {dh τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    {blk : CholBlockCert} {v_blk : Array ℤ} {μ_num μ_den q_num q_den : ℤ}
    (hcov : checkOrbitCoverage g.χ
      (fun p => decide (get1 g.h_arr p.1 - get1 g.h_arr p.2 == dh) &&
        decide (jPair g p != p || τ * pairSgnInt g p == 1))
      (jOrbitList g τ) blk.reps = true)
    (hchol : checkBlockCholPair blk.reps.size (orbW g (jOrbitList g τ) blk.reps)
      (orbM g (jOrbitList g τ) blk.reps) true v_blk μ_num μ_den q_num q_den
      blk.sc_p_num blk.sc_p_den blk.sc_m_num blk.sc_m_den blk.L_p blk.L_m = true)
    (V : Array (Array ℤ))
    (hV : vecOfMat2 g.χ V = vecOfMat2 g.χ (expandOrbVec32 g (jOrbitList g τ) blk.reps v_blk))
    (hN_pos : 0 < wDot2 g.χ g.w_arr V V)
    (x : Fin g.χ × Fin g.χ → ℝ)
    (hx_dh : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 - P.h p.2 ≠ dh → x p = 0)
    (hx_J : ∀ p : Fin g.χ × Fin g.χ, x (P.flip p.2, P.flip p.1) = (τ : ℝ) * (P.sgn p.1 * P.sgn p.2) * x p) :
    let S := simOfW (fun p => P.w p.1 * P.w p.2) (T_mps (matAOfArr g.χ g.A))
    let v_u : Fin g.χ × Fin g.χ → ℝ := fun p =>
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V p / Real.sqrt (wDot2 g.χ g.w_arr V V : ℝ)
    |dotProduct x (S.mulVec x) - ((μ_num : ℝ) / (μ_den : ℝ)) * (dotProduct v_u x) ^ 2| ≤
      ((q_num : ℝ) / (q_den : ℝ)) * dotProduct x x := by
  intro S v_u
  have hblk := jBlock_quad_eq P hτ hcov
  have hx := hblk.2 x hx_dh hx_J
  have hv := hx.2.2 v_blk
  have hN_r : (0 : ℝ) < (wDot2 g.χ g.w_arr V V : ℝ) := Int.cast_pos.mpr hN_pos
  have hv1 : dotProduct (fun p => Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V p)
      (fun p => Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V p) =
      1024 * ∑ a : Fin blk.reps.size, (orbW g (jOrbitList g τ) blk.reps a.1 : ℝ) * (get1 v_blk a.1 : ℝ) ^ 2 := by
    rw [hV]; exact hv.1
  have hv2 : dotProduct (fun p => Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V p) x =
      32 * ∑ a : Fin blk.reps.size, (orbW g (jOrbitList g τ) blk.reps a.1 : ℝ) * (get1 v_blk a.1 : ℝ) *
        (let pa := getRep blk.reps a.1; if h : pa.1 < g.χ ∧ pa.2 < g.χ then
          x (⟨pa.1, h.1⟩, ⟨pa.2, h.2⟩) / Real.sqrt (P.w ⟨pa.1, h.1⟩ * P.w ⟨pa.2, h.2⟩) else 0) := by
    rw [hV]; exact hv.2
  have hdefl := defl_sq_eq_ratio hN_r (wDot2_cast_real P V V).symm hv1 hv2
  have hq := quad_le_of_checkBlockCholPair hchol _ hblk.1 (fun _ _ => rfl)
    (fun a : Fin blk.reps.size => let pa := getRep blk.reps a.1
      if h : pa.1 < g.χ ∧ pa.2 < g.χ then
        x (⟨pa.1, h.1⟩, ⟨pa.2, h.2⟩) / Real.sqrt (P.w ⟨pa.1, h.1⟩ * P.w ⟨pa.2, h.2⟩) else 0)
  simp only [↓reduceIte] at hq
  rw [hx.1, hx.2.1]
  have hvu : (dotProduct v_u x) ^ 2 =
      (∑ a : Fin blk.reps.size, (orbW g (jOrbitList g τ) blk.reps a.1 : ℝ) * (get1 v_blk a.1 : ℝ) *
        (let pa := getRep blk.reps a.1; if h : pa.1 < g.χ ∧ pa.2 < g.χ then
          x (⟨pa.1, h.1⟩, ⟨pa.2, h.2⟩) / Real.sqrt (P.w ⟨pa.1, h.1⟩ * P.w ⟨pa.2, h.2⟩) else 0)) ^ 2 /
      ∑ a : Fin blk.reps.size, (orbW g (jOrbitList g τ) blk.reps a.1 : ℝ) * (get1 v_blk a.1 : ℝ) ^ 2 := hdefl
  rw [hvu, ← mul_div_assoc]; exact hq

/-- Opaque `Σ`-invariance quadratic identity (never unfolds `v`). -/
lemma sigma_inv_quad_eq {χ : ℕ} (M : Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ)
    (hSig : ∀ p q, M p q = M (p.2, p.1) (q.2, q.1)) (v : Fin χ × Fin χ → ℝ) :
    dotProduct (fun p => v (p.2, p.1)) (M.mulVec (fun p => v (p.2, p.1))) = dotProduct v (M.mulVec v) := by
  let eSig : Fin χ × Fin χ ≃ Fin χ × Fin χ :=
    ⟨fun p => (p.2, p.1), fun p => (p.2, p.1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc ∑ p : Fin χ × Fin χ, ∑ q : Fin χ × Fin χ, v (p.2, p.1) * (M p q * v (q.2, q.1))
      = ∑ p : Fin χ × Fin χ, ∑ q : Fin χ × Fin χ, v (p.2, p.1) * (M (p.2, p.1) (q.2, q.1) * v (q.2, q.1)) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hSig p q]
    _ = ∑ p : Fin χ × Fin χ, ∑ q : Fin χ × Fin χ, v p * (M p (q.2, q.1) * v (q.2, q.1)) :=
        Equiv.sum_comp eSig (fun p => ∑ q : Fin χ × Fin χ, v p * (M p (q.2, q.1) * v (q.2, q.1)))
    _ = ∑ p : Fin χ × Fin χ, ∑ q : Fin χ × Fin χ, v p * (M p q * v q) :=
        Finset.sum_congr rfl fun p _ => Equiv.sum_comp eSig (fun q => v p * (M p q * v q))

/-- Opaque `Σ`-invariance squared-residual identity (never unfolds `v`). -/
lemma sigma_inv_res_eq {χ : ℕ} (M : Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ)
    (hSig : ∀ p q, M p q = M (p.2, p.1) (q.2, q.1)) (μ : ℝ) (v : Fin χ × Fin χ → ℝ) :
    let v' : Fin χ × Fin χ → ℝ := fun p => v (p.2, p.1)
    dotProduct (M.mulVec v' - μ • v') (M.mulVec v' - μ • v') =
      dotProduct (M.mulVec v - μ • v) (M.mulVec v - μ • v) := by
  intro v'
  let eSig : Fin χ × Fin χ ≃ Fin χ × Fin χ :=
    ⟨fun p => (p.2, p.1), fun p => (p.2, p.1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  have hMv' : ∀ p, M.mulVec v' p = M.mulVec v (p.2, p.1) := fun p => by
    simp only [Matrix.mulVec, dotProduct, v']
    calc ∑ q : Fin χ × Fin χ, M p q * v (q.2, q.1)
        = ∑ q : Fin χ × Fin χ, M (p.2, p.1) (q.2, q.1) * v (q.2, q.1) :=
          Finset.sum_congr rfl fun q _ => by rw [hSig p q]
      _ = ∑ q : Fin χ × Fin χ, M (p.2, p.1) q * v q := Equiv.sum_comp eSig (fun q => M (p.2, p.1) q * v q)
  have hfn : (fun p => (M.mulVec v' - μ • v') p * (M.mulVec v' - μ • v') p) =
      fun p => (M.mulVec v - μ • v) (p.2, p.1) * (M.mulVec v - μ • v) (p.2, p.1) := by
    funext p; simp [v', hMv']
  change ∑ p : Fin χ × Fin χ, (M.mulVec v' - μ • v') p * (M.mulVec v' - μ • v') p =
    ∑ p : Fin χ × Fin χ, (M.mulVec v - μ • v) p * (M.mulVec v - μ • v) p
  rw [hfn]
  exact Equiv.sum_comp eSig (fun p => (M.mulVec v - μ • v) p * (M.mulVec v - μ • v) p)

set_option maxHeartbeats 1200000 in
/-- **Soundness of `checkWSymmBlocks`**: assembles all 9 verified symmetry blocks (6 `LDLᵀ` + 3 positive-vector)
over all 7 `dh` charge buckets and `⟨Σ, G_S⟩` / `J_S` involutions into the full rank-7 (`1 + 6`) deflated
operator bound `hS_def`! -/
lemma checkWSymmBlocks_bound (c : WSymmBlockMPSCert) (P : WSymmGeomProps c.geom)
    (hblks : checkWSymmBlocks c = true)
    (hV0_eq : vecOfMat2 c.geom.χ c.V0 =
      vecOfMat2 c.geom.χ (expandOrbVec32 c.geom (k4OrbitList c.geom 1 1) c.blk_0_pp.reps c.v0_blk))
    (hV1_eq : vecOfMat2 c.geom.χ c.V1 =
      vecOfMat2 c.geom.χ (expandOrbVec32 c.geom (k4OrbitList c.geom 1 (-1)) c.blk_0_pm.reps c.v1_blk))
    (hV2_eq : vecOfMat2 c.geom.χ c.V2 =
      vecOfMat2 c.geom.χ (expandOrbVec32 c.geom (jOrbitList c.geom (-1)) c.blk_2_m.reps c.v2_blk))
    (hV4_eq : vecOfMat2 c.geom.χ c.V4 =
      vecOfMat2 c.geom.χ (expandOrbVec32 c.geom (k4OrbitList c.geom (-1) (-1)) c.blk_0_mm.reps c.v4_blk))
    (hV5_eq : vecOfMat2 c.geom.χ c.V5 =
      vecOfMat2 c.geom.χ (expandOrbVec32 c.geom (jOrbitList c.geom 1) c.blk_2_p.reps c.v5_blk))
    (hN0_pos : 0 < wDot2 c.geom.χ c.geom.w_arr c.V0 c.V0)
    (hN1_pos : 0 < wDot2 c.geom.χ c.geom.w_arr c.V1 c.V1)
    (hN2_pos : 0 < wDot2 c.geom.χ c.geom.w_arr c.V2 c.V2)
    (hN4_pos : 0 < wDot2 c.geom.χ c.geom.w_arr c.V4 c.V4)
    (hN5_pos : 0 < wDot2 c.geom.χ c.geom.w_arr c.V5 c.V5)
    (hv0_symm : checkVecSymmK4 c.geom 1 1 c.V0 = true)
    (hv1_symm : checkVecSymmK4 c.geom 1 (-1) c.V1 = true)
    (hv2_symm : checkVecSymmJ c.geom (-1) c.V2 = true)
    (hv4_symm : checkVecSymmK4 c.geom (-1) (-1) c.V4 = true)
    (hv5_symm : checkVecSymmJ c.geom 1 c.V5 = true)
    (hv0_supp : ∀ p : Fin c.geom.χ × Fin c.geom.χ, P.h p.1 ≠ P.h p.2 →
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 c.geom.χ c.V0 p /
        Real.sqrt (wDot2 c.geom.χ c.geom.w_arr c.V0 c.V0 : ℝ) = 0)
    (hv1_supp : ∀ p : Fin c.geom.χ × Fin c.geom.χ, P.h p.1 ≠ P.h p.2 →
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 c.geom.χ c.V1 p /
        Real.sqrt (wDot2 c.geom.χ c.geom.w_arr c.V1 c.V1 : ℝ) = 0)
    (hv2_supp : ∀ p : Fin c.geom.χ × Fin c.geom.χ, P.h p.1 - P.h p.2 ≠ 1 →
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 c.geom.χ c.V2 p /
        Real.sqrt (wDot2 c.geom.χ c.geom.w_arr c.V2 c.V2 : ℝ) = 0)
    (hv4_supp : ∀ p : Fin c.geom.χ × Fin c.geom.χ, P.h p.1 ≠ P.h p.2 →
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 c.geom.χ c.V4 p /
        Real.sqrt (wDot2 c.geom.χ c.geom.w_arr c.V4 c.V4 : ℝ) = 0)
    (hv5_supp : ∀ p : Fin c.geom.χ × Fin c.geom.χ, P.h p.1 - P.h p.2 ≠ 1 →
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 c.geom.χ c.V5 p /
        Real.sqrt (wDot2 c.geom.χ c.geom.w_arr c.V5 c.V5 : ℝ) = 0) :
    let g := c.geom
    let S := simOfW (fun p => P.w p.1 * P.w p.2) (T_mps (matAOfArr g.χ g.A))
    let V0 := c.V0
    let V1 := c.V1
    let V2 := c.V2
    let V4 := c.V4
    let V5 := c.V5
    let v0_u : Fin g.χ × Fin g.χ → ℝ := fun p =>
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V0 p / Real.sqrt (wDot2 g.χ g.w_arr V0 V0 : ℝ)
    let v1_u : Fin g.χ × Fin g.χ → ℝ := fun p =>
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V1 p / Real.sqrt (wDot2 g.χ g.w_arr V1 V1 : ℝ)
    let v2_u : Fin g.χ × Fin g.χ → ℝ := fun p =>
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V2 p / Real.sqrt (wDot2 g.χ g.w_arr V2 V2 : ℝ)
    let v3_u : Fin g.χ × Fin g.χ → ℝ := fun p => v2_u (p.2, p.1)
    let v4_u : Fin g.χ × Fin g.χ → ℝ := fun p =>
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V4 p / Real.sqrt (wDot2 g.χ g.w_arr V4 V4 : ℝ)
    let v5_u : Fin g.χ × Fin g.χ → ℝ := fun p =>
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V5 p / Real.sqrt (wDot2 g.χ g.w_arr V5 V5 : ℝ)
    let v6_u : Fin g.χ × Fin g.χ → ℝ := fun p => v5_u (p.2, p.1)
    let μt1_r : ℝ := (c.μt1_num : ℝ) / (c.μt1_den : ℝ)
    let μt2_r : ℝ := (c.μt2_num : ℝ) / (c.μt2_den : ℝ)
    ∀ x : Fin g.χ × Fin g.χ → ℝ,
      |dotProduct x (S.mulVec x) - ((c.μ0_num : ℝ) / (c.μ0_den : ℝ)) * (dotProduct v0_u x) ^ 2 -
        ∑ m : Fin 6, (![μt1_r, μt1_r, μt1_r, μt2_r, μt2_r, μt2_r] m) *
          (dotProduct (![v1_u, v2_u, v3_u, v4_u, v5_u, v6_u] m) x) ^ 2| ≤
        ((c.q_num : ℝ) / (c.q_den : ℝ)) * dotProduct x x := by
  intro g S V0 V1 V2 V4 V5 v0_u v1_u v2_u v3_u v4_u v5_u v6_u μt1_r μt2_r x
  unfold checkWSymmBlocks at hblks
  simp only [Bool.and_eq_true] at hblks
  rcases hblks with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcov_0pp, hchol_0pp⟩, ⟨hcov_0pm, hchol_0pm⟩⟩, ⟨hcov_0mp, hpos_0mp⟩⟩,
    ⟨hcov_0mm, hchol_0mm⟩⟩, ⟨hcov_2p, hchol_2p⟩⟩, ⟨hcov_2m, hchol_2m⟩⟩,
    ⟨hcov_4p, hchol_4p⟩⟩, ⟨hcov_4m, hpos_4m⟩⟩, ⟨hcov_6, hpos_6⟩⟩
  let q_r : ℝ := (c.q_num : ℝ) / (c.q_den : ℝ)
  let μ0_r : ℝ := (c.μ0_num : ℝ) / (c.μ0_den : ℝ)
  have hS_symm : Sᵀ = S := by
    have hh := simOfW_isHermitian (fun p => P.w p.1 * P.w p.2) (fun p => mul_pos (P.hw_pos p.1) (P.hw_pos p.2))
      (T_mps (matAOfArr g.χ g.A)) P.hW_T
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have hS_Sig : ∀ p q : Fin g.χ × Fin g.χ, S (p.2, p.1) (q.2, q.1) = S p q := fun p q => by
    simp only [S, simOfW, Matrix.of_apply, (T_and_B_sigma_inv _ 0 0 p q).1, mul_comm (P.w p.2), mul_comm (P.w q.2)]
  have hS_J : ∀ p q : Fin g.χ × Fin g.χ,
      S (P.flip p.2, P.flip p.1) (P.flip q.2, P.flip q.1) =
        (P.sgn p.1 * P.sgn p.2) * (P.sgn q.1 * P.sgn q.2) * S p q := fun p q => by
    rw [hS_Sig (P.flip p.1, P.flip p.2) (P.flip q.1, P.flip q.2)]; exact P.hS_G p q
  -- Involutions `Sig`, `G`, `J`
  let Sig : Fin g.χ × Fin g.χ → Fin g.χ × Fin g.χ := fun p => (p.2, p.1)
  let G : Fin g.χ × Fin g.χ → Fin g.χ × Fin g.χ := fun p => (P.flip p.1, P.flip p.2)
  let J : Fin g.χ × Fin g.χ → Fin g.χ × Fin g.χ := fun p => (P.flip p.2, P.flip p.1)
  let σ : Fin g.χ × Fin g.χ → ℝ := fun p => P.sgn p.1 * P.sgn p.2
  have hSig2 : ∀ p, Sig (Sig p) = p := fun ⟨_, _⟩ => rfl
  have hG2 : ∀ p, G (G p) = p := fun p => Prod.ext (P.hflip_inv p.1) (P.hflip_inv p.2)
  have hJ2 : ∀ p, J (J p) = p := fun p => Prod.ext (P.hflip_inv p.1) (P.hflip_inv p.2)
  have hσ2 : ∀ p, (σ p) ^ 2 = 1 := fun p => by
    dsimp only [σ]; rw [mul_pow, P.hsgn_sq p.1, P.hsgn_sq p.2, one_mul]
  have hσG : ∀ p, σ (G p) = σ p := fun p => by
    dsimp only [σ, G]; rw [P.hsgn_flip p.1, P.hsgn_flip p.2]; ring
  have hσJ : ∀ p, σ (J p) = σ p := fun p => by
    dsimp only [σ, J]; rw [P.hsgn_flip p.2, P.hsgn_flip p.1]; ring
  have hv0_eig := vecSymmK4_sound P hv0_symm (Real.sqrt (wDot2 g.χ g.w_arr V0 V0 : ℝ))
  have hv1_eig := vecSymmK4_sound P hv1_symm (Real.sqrt (wDot2 g.χ g.w_arr V1 V1 : ℝ))
  have hv2_eig := vecSymmJ_sound P hv2_symm (Real.sqrt (wDot2 g.χ g.w_arr V2 V2 : ℝ))
  have hv4_eig := vecSymmK4_sound P hv4_symm (Real.sqrt (wDot2 g.χ g.w_arr V4 V4 : ℝ))
  have hv5_eig := vecSymmJ_sound P hv5_symm (Real.sqrt (wDot2 g.χ g.w_arr V5 V5 : ℝ))
  -- Bucket decomposition on `dhBucket (P.h p.1 - P.h p.2) : Fin 7`
  let bkt : Fin g.χ × Fin g.χ → Fin 7 := fun p => dhBucket (P.h p.1 - P.h p.2)
  have hS_bkt : ∀ p q, bkt p ≠ bkt q → S p q = 0 := fun p q hne => by
    have hdh : P.h p.1 - P.h p.2 ≠ P.h q.1 - P.h q.2 := fun h => hne (by simp [bkt, h])
    dsimp only [S, simOfW]; rw [Matrix.of_apply, P.hT_u1 p q hdh, zero_mul]
  have hsplit := quad_split_buckets S bkt hS_bkt x
  let xb : Fin 7 → (Fin g.χ × Fin g.χ → ℝ) := fun k p => if bkt p = k then x p else 0
  -- Support inner products onto buckets `0, 1, 2`
  have hv0_bkt : dotProduct v0_u x = dotProduct v0_u (xb 0) :=
    dotProduct_supported_bucket bkt 0 v0_u x fun p hp => hv0_supp p fun h =>
      hp (by simp [bkt, dhBucket, h])
  have hv1_bkt : dotProduct v1_u x = dotProduct v1_u (xb 0) :=
    dotProduct_supported_bucket bkt 0 v1_u x fun p hp => hv1_supp p fun h =>
      hp (by simp [bkt, dhBucket, h])
  have hv2_bkt : dotProduct v2_u x = dotProduct v2_u (xb 1) :=
    dotProduct_supported_bucket bkt 1 v2_u x fun p hp => hv2_supp p fun h =>
      hp (by simp [bkt, dhBucket, h])
  have hv3_bkt : dotProduct v3_u x = dotProduct v3_u (xb 2) :=
    dotProduct_supported_bucket bkt 2 v3_u x fun p hp => hv2_supp (p.2, p.1) fun h =>
      hp (by
        have h1 : P.h p.2 - P.h p.1 = 1 := h
        have h2 : P.h p.1 - P.h p.2 = -1 := by omega
        simp [bkt, dhBucket, h2])
  have hv4_bkt : dotProduct v4_u x = dotProduct v4_u (xb 0) :=
    dotProduct_supported_bucket bkt 0 v4_u x fun p hp => hv4_supp p fun h =>
      hp (by simp [bkt, dhBucket, h])
  have hv5_bkt : dotProduct v5_u x = dotProduct v5_u (xb 1) :=
    dotProduct_supported_bucket bkt 1 v5_u x fun p hp => hv5_supp p fun h =>
      hp (by simp [bkt, dhBucket, h])
  have hv6_bkt : dotProduct v6_u x = dotProduct v6_u (xb 2) :=
    dotProduct_supported_bucket bkt 2 v6_u x fun p hp => hv5_supp (p.2, p.1) fun h =>
      hp (by
        have h1 : P.h p.2 - P.h p.1 = 1 := h
        have h2 : P.h p.1 - P.h p.2 = -1 := by omega
        simp [bkt, dhBucket, h2])
  -- Helper: `Σ`-transport of `S` quadratic form & norm
  let eSig : Fin g.χ × Fin g.χ ≃ Fin g.χ × Fin g.χ := ⟨Sig, Sig, hSig2, hSig2⟩
  have hSig_norm : ∀ z : Fin g.χ × Fin g.χ → ℝ,
      dotProduct (fun p => z (Sig p)) (fun p => z (Sig p)) = dotProduct z z := fun z =>
    Equiv.sum_comp eSig (fun p => z p * z p)
  have hSig_quad : ∀ z : Fin g.χ × Fin g.χ → ℝ,
      dotProduct (fun p => z (Sig p)) (S.mulVec (fun p => z (Sig p))) = dotProduct z (S.mulVec z) := fun z => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc ∑ p, ∑ q, z (Sig p) * (S p q * z (Sig q))
        = ∑ p, ∑ q, z (Sig p) * (S (Sig p) (Sig q) * z (Sig q)) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hS_Sig]
      _ = ∑ p, ∑ q, z p * (S p (Sig q) * z (Sig q)) :=
          Equiv.sum_comp eSig (fun p => ∑ q, z p * (S p (Sig q) * z (Sig q)))
      _ = ∑ p, ∑ q, z p * (S p q * z q) :=
          Finset.sum_congr rfl fun p _ => Equiv.sum_comp eSig (fun q => z p * (S p q * z q))
  -- Bucket 0 (`dh = 0`): split by `Σ` then `G`, apply `0pp, 0pm, 0mp, 0mm` (3 deflated: `v0, v1, v4`)!
  have hb0 : |dotProduct (xb 0) (S.mulVec (xb 0)) - μ0_r * (dotProduct v0_u (xb 0)) ^ 2 -
      μt1_r * (dotProduct v1_u (xb 0)) ^ 2 - μt2_r * (dotProduct v4_u (xb 0)) ^ 2| ≤
      q_r * dotProduct (xb 0) (xb 0) := by
    have hspS := quad_split_signed_involution S hS_symm Sig (fun _ => 1) hSig2
      (fun _ => by norm_num) (fun _ => rfl) (fun p q => by simp [Sig, hS_Sig]) (xb 0)
    set xp := fun p => (xb 0 p + 1 * xb 0 (Sig p)) / 2
    set xm := fun p => (xb 0 p - 1 * xb 0 (Sig p)) / 2
    have hspGp := quad_split_signed_involution S hS_symm G σ hG2 hσ2 hσG P.hS_G xp
    have hspGm := quad_split_signed_involution S hS_symm G σ hG2 hσ2 hσG P.hS_G xm
    set xpp := fun p => (xp p + σ p * xp (G p)) / 2
    set xpm := fun p => (xp p - σ p * xp (G p)) / 2
    set xmp := fun p => (xm p + σ p * xm (G p)) / 2
    set xmm := fun p => (xm p - σ p * xm (G p)) / 2
    -- Support `dh = 0` preserved by `Sig` and `G`
    have hxb0_s : ∀ p, P.h p.1 ≠ P.h p.2 → xb 0 p = 0 := fun p hne => by
      have hbne : bkt p ≠ 0 := by
        dsimp only [bkt, dhBucket]; split_ifs <;> first | omega | decide
      simp [xb, hbne]
    have hxp_s : ∀ p, P.h p.1 ≠ P.h p.2 → xp p = 0 := fun p hne => by
      simp [xp, Sig, hxb0_s p hne, hxb0_s (p.2, p.1) hne.symm]
    have hxm_s : ∀ p, P.h p.1 ≠ P.h p.2 → xm p = 0 := fun p hne => by
      simp [xm, Sig, hxb0_s p hne, hxb0_s (p.2, p.1) hne.symm]
    have hG_ne : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 ≠ P.h p.2 → P.h (P.flip p.1) ≠ P.h (P.flip p.2) := fun p hne => by
      rw [P.hh_flip, P.hh_flip]; omega
    have hxpp_s : ∀ p, P.h p.1 ≠ P.h p.2 → xpp p = 0 := fun p hne => by
      have h2 : xp (G p) = 0 := hxp_s (G p) (hG_ne p hne)
      simp [xpp, hxp_s p hne, h2]
    have hxpm_s : ∀ p, P.h p.1 ≠ P.h p.2 → xpm p = 0 := fun p hne => by
      have h2 : xp (G p) = 0 := hxp_s (G p) (hG_ne p hne)
      simp [xpm, hxp_s p hne, h2]
    have hxmp_s : ∀ p, P.h p.1 ≠ P.h p.2 → xmp p = 0 := fun p hne => by
      have h2 : xm (G p) = 0 := hxm_s (G p) (hG_ne p hne)
      simp [xmp, hxm_s p hne, h2]
    have hxmm_s : ∀ p, P.h p.1 ≠ P.h p.2 → xmm p = 0 := fun p hne => by
      have h2 : xm (G p) = 0 := hxm_s (G p) (hG_ne p hne)
      simp [xmm, hxm_s p hne, h2]
    -- `Σ`-eigenfunction preserved by `G`-projection (since `Σ` commutes with `G` and `σ(Σ p) = σ p`)
    have hxpp_Sig : ∀ p, xpp (p.2, p.1) = (1 : ℤ) * xpp p := fun p => by
      have h1 := hspS.1 p; have h2 := hspS.1 (G p)
      have hGsig : G (p.2, p.1) = Sig (G p) := rfl
      have hσsig : σ (p.2, p.1) = σ p := mul_comm _ _
      simp only [xpp, hGsig, hσsig, Int.cast_one, one_mul]
      change (xp (Sig p) + σ p * xp (Sig (G p))) / 2 = (xp p + σ p * xp (G p)) / 2
      rw [h1, h2]; ring
    have hxpm_Sig : ∀ p, xpm (p.2, p.1) = (1 : ℤ) * xpm p := fun p => by
      have h1 := hspS.1 p; have h2 := hspS.1 (G p)
      have hGsig : G (p.2, p.1) = Sig (G p) := rfl
      have hσsig : σ (p.2, p.1) = σ p := mul_comm _ _
      simp only [xpm, hGsig, hσsig, Int.cast_one, one_mul]
      change (xp (Sig p) - σ p * xp (Sig (G p))) / 2 = (xp p - σ p * xp (G p)) / 2
      rw [h1, h2]; ring
    have hxmp_Sig : ∀ p, xmp (p.2, p.1) = ((-1 : ℤ) : ℝ) * xmp p := fun p => by
      have h1 := hspS.2.1 p; have h2 := hspS.2.1 (G p)
      have hGsig : G (p.2, p.1) = Sig (G p) := rfl
      have hσsig : σ (p.2, p.1) = σ p := mul_comm _ _
      simp only [xmp, hGsig, hσsig, Int.cast_neg, Int.cast_one]
      change (xm (Sig p) + σ p * xm (Sig (G p))) / 2 = -1 * ((xm p + σ p * xm (G p)) / 2)
      rw [h1, h2]; ring
    have hxmm_Sig : ∀ p, xmm (p.2, p.1) = ((-1 : ℤ) : ℝ) * xmm p := fun p => by
      have h1 := hspS.2.1 p; have h2 := hspS.2.1 (G p)
      have hGsig : G (p.2, p.1) = Sig (G p) := rfl
      have hσsig : σ (p.2, p.1) = σ p := mul_comm _ _
      simp only [xmm, hGsig, hσsig, Int.cast_neg, Int.cast_one]
      change (xm (Sig p) - σ p * xm (Sig (G p))) / 2 = -1 * ((xm p - σ p * xm (G p)) / 2)
      rw [h1, h2]; ring
    -- Project `v0_u` onto `xpp`, `v1_u` onto `xpm`, and `v4_u` onto `xmm`!
    have hv0_proj : dotProduct v0_u (xb 0) = dotProduct v0_u xpp := by
      have h1 := (dotProduct_involution_eig Sig (fun _ => 1) 1 hSig2 (fun _ => by norm_num) (fun _ => rfl)
        v0_u (xb 0) (fun p => by simpa [Sig] using hv0_eig.1 p)).1 rfl
      have h2 := (dotProduct_involution_eig G σ 1 hG2 hσ2 hσG
        v0_u xp (fun p => by simpa [G, σ] using hv0_eig.2 p)).1 rfl
      exact h1.1.trans h2.1
    have hv1_proj : dotProduct v1_u (xb 0) = dotProduct v1_u xpm := by
      have h1 := (dotProduct_involution_eig Sig (fun _ => 1) 1 hSig2 (fun _ => by norm_num) (fun _ => rfl)
        v1_u (xb 0) (fun p => by simpa [Sig] using hv1_eig.1 p)).1 rfl
      have h2 := (dotProduct_involution_eig G σ (-1) hG2 hσ2 hσG
        v1_u xp (fun p => by simpa [G, σ] using hv1_eig.2 p)).2 rfl
      exact h1.1.trans h2.1
    have hv4_proj : dotProduct v4_u (xb 0) = dotProduct v4_u xmm := by
      have h1 := (dotProduct_involution_eig Sig (fun _ => 1) (-1) hSig2 (fun _ => by norm_num) (fun _ => rfl)
        v4_u (xb 0) (fun p => by simpa [Sig] using hv4_eig.1 p)).2 rfl
      have h2 := (dotProduct_involution_eig G σ (-1) hG2 hσ2 hσG
        v4_u xm (fun p => by simpa [G, σ] using hv4_eig.2 p)).2 rfl
      exact h1.1.trans h2.1
    -- Apply the 4 `K4` blocks (`0pp, 0pm, 0mp, 0mm`)!
    have h0pp : |dotProduct xpp (S.mulVec xpp) - μ0_r * (dotProduct v0_u xpp) ^ 2| ≤ q_r * dotProduct xpp xpp :=
      k4_chol_defl_bound P (Or.inl rfl) (Or.inl rfl) hcov_0pp hchol_0pp V0 hV0_eq hN0_pos
        xpp hxpp_s hxpp_Sig (fun p => by simpa [G, σ] using hspGp.1 p)
    have h0pm : |dotProduct xpm (S.mulVec xpm) - μt1_r * (dotProduct v1_u xpm) ^ 2| ≤ q_r * dotProduct xpm xpm :=
      k4_chol_defl_bound P (Or.inl rfl) (Or.inr rfl) hcov_0pm hchol_0pm V1 hV1_eq hN1_pos
        xpm hxpm_s hxpm_Sig (fun p => by
          have h := hspGp.2.1 p; simp only [Int.cast_neg, Int.cast_one]; dsimp only [G, σ] at h; linarith)
    have h0mp : |dotProduct xmp (S.mulVec xmp)| ≤ q_r * dotProduct xmp xmp := by
      have hblk := k4Block_quad_eq P (Or.inr rfl) (Or.inl rfl) hcov_0mp
      have hx := hblk.2 xmp hxmp_s hxmp_Sig (fun p => by simpa [G, σ] using hspGm.1 p)
      rw [hx.1, hx.2.1]
      exact quad_le_of_checkPosVecFn hpos_0mp _ hblk.1 (fun _ _ => rfl) _
    have h0mm : |dotProduct xmm (S.mulVec xmm) - μt2_r * (dotProduct v4_u xmm) ^ 2| ≤ q_r * dotProduct xmm xmm :=
      k4_chol_defl_bound P (Or.inr rfl) (Or.inr rfl) hcov_0mm hchol_0mm V4 hV4_eq hN4_pos
        xmm hxmm_s hxmm_Sig (fun p => by
          have h := hspGm.2.1 p; simp only [Int.cast_neg, Int.cast_one]; dsimp only [G, σ] at h; linarith)
    -- Combine 4 orthogonal `K4` bounds via triangle inequality!
    have hq_sum : dotProduct (xb 0) (S.mulVec (xb 0)) =
        dotProduct xpp (S.mulVec xpp) + dotProduct xpm (S.mulVec xpm) +
        dotProduct xmp (S.mulVec xmp) + dotProduct xmm (S.mulVec xmm) := by
      linarith only [hspS.2.2.2, hspGp.2.2.2, hspGm.2.2.2]
    have hn_sum : dotProduct (xb 0) (xb 0) =
        dotProduct xpp xpp + dotProduct xpm xpm + dotProduct xmp xmp + dotProduct xmm xmm := by
      linarith only [hspS.2.2.1, hspGp.2.2.1, hspGm.2.2.1]
    rw [hq_sum, hn_sum, hv0_proj, hv1_proj, hv4_proj]
    have h1 := abs_le.mp h0pp; have h2 := abs_le.mp h0pm
    have h3 := abs_le.mp h0mp; have h4 := abs_le.mp h0mm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Bucket 1 (`dh = +1`): split by `J_S`, apply `2p` (deflated by `v5, μt2`) & `2m` (deflated by `v2, μt1`)!
  have hb1_gen : ∀ z : Fin g.χ × Fin g.χ → ℝ, (∀ p, P.h p.1 - P.h p.2 ≠ 1 → z p = 0) →
      |dotProduct z (S.mulVec z) - μt1_r * (dotProduct v2_u z) ^ 2 - μt2_r * (dotProduct v5_u z) ^ 2| ≤
        q_r * dotProduct z z := by
    intro z hz_s
    have hspJ := quad_split_signed_involution S hS_symm J σ hJ2 hσ2 hσJ hS_J z
    set zp := fun p => (z p + σ p * z (J p)) / 2
    set zm := fun p => (z p - σ p * z (J p)) / 2
    have hJ_dh : ∀ p : Fin g.χ × Fin g.χ, P.h (P.flip p.2) - P.h (P.flip p.1) = P.h p.1 - P.h p.2 := fun p => by
      rw [P.hh_flip, P.hh_flip]; omega
    have hzp_s : ∀ p, P.h p.1 - P.h p.2 ≠ 1 → zp p = 0 := fun p hne => by
      simp [zp, J, hz_s p hne, hz_s (P.flip p.2, P.flip p.1) (by rw [hJ_dh]; exact hne)]
    have hzm_s : ∀ p, P.h p.1 - P.h p.2 ≠ 1 → zm p = 0 := fun p hne => by
      simp [zm, J, hz_s p hne, hz_s (P.flip p.2, P.flip p.1) (by rw [hJ_dh]; exact hne)]
    have hv2_proj : dotProduct v2_u z = dotProduct v2_u zm :=
      ((dotProduct_involution_eig J σ (-1) hJ2 hσ2 hσJ v2_u z (fun p => by simpa [J, σ] using hv2_eig p)).2 rfl).1
    have hv5_proj : dotProduct v5_u z = dotProduct v5_u zp :=
      ((dotProduct_involution_eig J σ 1 hJ2 hσ2 hσJ v5_u z (fun p => by simpa [J, σ] using hv5_eig p)).1 rfl).1
    have h2p : |dotProduct zp (S.mulVec zp) - μt2_r * (dotProduct v5_u zp) ^ 2| ≤ q_r * dotProduct zp zp :=
      j_chol_defl_bound P (dh := 1) (Or.inl rfl) hcov_2p hchol_2p V5 hV5_eq hN5_pos
        zp hzp_s (fun p => by simpa [J, σ] using hspJ.1 p)
    have h2m : |dotProduct zm (S.mulVec zm) - μt1_r * (dotProduct v2_u zm) ^ 2| ≤ q_r * dotProduct zm zm :=
      j_chol_defl_bound P (dh := 1) (Or.inr rfl) hcov_2m hchol_2m V2 hV2_eq hN2_pos
        zm hzm_s (fun p => by
          have h := hspJ.2.1 p; simp only [Int.cast_neg, Int.cast_one]; dsimp only [J, σ] at h; linarith)
    rw [hspJ.2.2.1, hspJ.2.2.2, hv2_proj, hv5_proj]
    have h1 := abs_le.mp h2p; have h2 := abs_le.mp h2m
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb1 : |dotProduct (xb 1) (S.mulVec (xb 1)) - μt1_r * (dotProduct v2_u (xb 1)) ^ 2 -
      μt2_r * (dotProduct v5_u (xb 1)) ^ 2| ≤ q_r * dotProduct (xb 1) (xb 1) :=
    hb1_gen (xb 1) fun p hne => by
      have hbne : bkt p ≠ 1 := by dsimp only [bkt, dhBucket]; split_ifs <;> first | omega | decide
      simp [xb, hbne]
  -- Bucket 2 (`dh = -1`): `Σ`-mirror of Bucket 1!
  have hb2 : |dotProduct (xb 2) (S.mulVec (xb 2)) - μt1_r * (dotProduct v3_u (xb 2)) ^ 2 -
      μt2_r * (dotProduct v6_u (xb 2)) ^ 2| ≤ q_r * dotProduct (xb 2) (xb 2) := by
    let z : Fin g.χ × Fin g.χ → ℝ := fun p => xb 2 (Sig p)
    have hz_s : ∀ p, P.h p.1 - P.h p.2 ≠ 1 → z p = 0 := fun p hne => by
      have hbne : bkt (Sig p) ≠ 2 := by dsimp only [bkt, Sig, dhBucket]; split_ifs <;> first | omega | decide
      simp [z, xb, hbne]
    have hv3_eq : dotProduct v3_u (xb 2) = dotProduct v2_u z :=
      Equiv.sum_comp eSig (fun p => v2_u p * z p)
    have hv6_eq : dotProduct v6_u (xb 2) = dotProduct v5_u z :=
      Equiv.sum_comp eSig (fun p => v5_u p * z p)
    rw [← hSig_quad (xb 2), ← hSig_norm (xb 2), hv3_eq, hv6_eq]
    exact hb1_gen z hz_s
  -- Bucket 3 (`dh = +2`): split by `J_S`, apply `4p` (signed Cholesky!) & `4m` (PosVec)!
  have hb3_gen : ∀ z : Fin g.χ × Fin g.χ → ℝ, (∀ p, P.h p.1 - P.h p.2 ≠ 2 → z p = 0) →
      |dotProduct z (S.mulVec z)| ≤ q_r * dotProduct z z := by
    intro z hz_s
    have hspJ := quad_split_signed_involution S hS_symm J σ hJ2 hσ2 hσJ hS_J z
    set zp := fun p => (z p + σ p * z (J p)) / 2
    set zm := fun p => (z p - σ p * z (J p)) / 2
    have hJ_dh : ∀ p : Fin g.χ × Fin g.χ, P.h (P.flip p.2) - P.h (P.flip p.1) = P.h p.1 - P.h p.2 := fun p => by
      rw [P.hh_flip, P.hh_flip]; omega
    have hzp_s : ∀ p, P.h p.1 - P.h p.2 ≠ 2 → zp p = 0 := fun p hne => by
      simp [zp, J, hz_s p hne, hz_s (P.flip p.2, P.flip p.1) (by rw [hJ_dh]; exact hne)]
    have hzm_s : ∀ p, P.h p.1 - P.h p.2 ≠ 2 → zm p = 0 := fun p hne => by
      simp [zm, J, hz_s p hne, hz_s (P.flip p.2, P.flip p.1) (by rw [hJ_dh]; exact hne)]
    have h4p : |dotProduct zp (S.mulVec zp)| ≤ q_r * dotProduct zp zp := by
      have hblk := jBlock_quad_eq P (dh := 2) (Or.inl rfl) hcov_4p
      have hx := hblk.2 zp hzp_s (fun p => by simpa [J, σ] using hspJ.1 p)
      rw [hx.1, hx.2.1]
      have hq := quad_le_of_checkBlockCholPair hchol_4p _ hblk.1 (fun _ _ => rfl)
        (fun a : Fin c.blk_4_p.reps.size => let pa := getRep c.blk_4_p.reps a.1
          if h : pa.1 < g.χ ∧ pa.2 < g.χ then
            zp (⟨pa.1, h.1⟩, ⟨pa.2, h.2⟩) / Real.sqrt (P.w ⟨pa.1, h.1⟩ * P.w ⟨pa.2, h.2⟩) else 0)
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hq
      exact hq
    have h4m : |dotProduct zm (S.mulVec zm)| ≤ q_r * dotProduct zm zm := by
      have hblk := jBlock_quad_eq P (dh := 2) (Or.inr rfl) hcov_4m
      have hx := hblk.2 zm hzm_s (fun p => by
        have h := hspJ.2.1 p; simp only [Int.cast_neg, Int.cast_one]; dsimp only [J, σ] at h; linarith)
      rw [hx.1, hx.2.1]
      simpa only [q_r] using quad_le_of_checkPosVecFn hpos_4m _ hblk.1 (fun _ _ => rfl) _
    rw [hspJ.2.2.1, hspJ.2.2.2]
    have h1 := abs_le.mp h4p; have h2 := abs_le.mp h4m
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb3 : |dotProduct (xb 3) (S.mulVec (xb 3))| ≤ q_r * dotProduct (xb 3) (xb 3) :=
    hb3_gen (xb 3) fun p hne => by
      have hbne : bkt p ≠ 3 := by dsimp only [bkt, dhBucket]; split_ifs <;> first | omega | decide
      simp [xb, hbne]
  -- Bucket 4 (`dh = -2`): `Σ`-mirror of Bucket 3!
  have hb4 : |dotProduct (xb 4) (S.mulVec (xb 4))| ≤ q_r * dotProduct (xb 4) (xb 4) := by
    let z : Fin g.χ × Fin g.χ → ℝ := fun p => xb 4 (Sig p)
    have hz_s : ∀ p, P.h p.1 - P.h p.2 ≠ 2 → z p = 0 := fun p hne => by
      have hbne : bkt (Sig p) ≠ 4 := by dsimp only [bkt, Sig, dhBucket]; split_ifs <;> first | omega | decide
      simp [z, xb, hbne]
    rw [← hSig_quad (xb 4), ← hSig_norm (xb 4)]
    exact hb3_gen z hz_s
  -- Bucket 5 (`3 ≤ dh`): raw positive-vector block!
  have hb5 : |dotProduct (xb 5) (S.mulVec (xb 5))| ≤ q_r * dotProduct (xb 5) (xb 5) :=
    rawBlock_posVec_bound P hcov_6 hpos_6 (xb 5) fun p hne => by
      have hbne : bkt p ≠ 5 := by dsimp only [bkt, dhBucket]; split_ifs <;> first | omega | decide
      simp [xb, hbne]
  -- Bucket 6 (`dh ≤ -3`): `Σ`-mirror of Bucket 5!
  have hb6 : |dotProduct (xb 6) (S.mulVec (xb 6))| ≤ q_r * dotProduct (xb 6) (xb 6) := by
    let z : Fin g.χ × Fin g.χ → ℝ := fun p => xb 6 (Sig p)
    have hz_s : ∀ p, ¬(3 ≤ P.h p.1 - P.h p.2) → z p = 0 := fun p hne => by
      have hbne : bkt (Sig p) ≠ 6 := by dsimp only [bkt, Sig, dhBucket]; split_ifs <;> first | omega | decide
      simp [z, xb, hbne]
    rw [← hSig_quad (xb 6), ← hSig_norm (xb 6)]
    exact rawBlock_posVec_bound P hcov_6 hpos_6 z hz_s
  -- Sum all 7 orthogonal buckets!
  have hsum7_S : dotProduct x (S.mulVec x) =
      dotProduct (xb 0) (S.mulVec (xb 0)) + dotProduct (xb 1) (S.mulVec (xb 1)) +
      dotProduct (xb 2) (S.mulVec (xb 2)) + dotProduct (xb 3) (S.mulVec (xb 3)) +
      dotProduct (xb 4) (S.mulVec (xb 4)) + dotProduct (xb 5) (S.mulVec (xb 5)) +
      dotProduct (xb 6) (S.mulVec (xb 6)) := by
    rw [hsplit.2, Fin.sum_univ_seven]
  have hsum7_n : dotProduct x x =
      dotProduct (xb 0) (xb 0) + dotProduct (xb 1) (xb 1) + dotProduct (xb 2) (xb 2) +
      dotProduct (xb 3) (xb 3) + dotProduct (xb 4) (xb 4) + dotProduct (xb 5) (xb 5) +
      dotProduct (xb 6) (xb 6) := by
    rw [hsplit.1, Fin.sum_univ_seven]
  have hsum6 : ∑ m : Fin 6, (![μt1_r, μt1_r, μt1_r, μt2_r, μt2_r, μt2_r] m) *
        (dotProduct (![v1_u, v2_u, v3_u, v4_u, v5_u, v6_u] m) x) ^ 2 =
      μt1_r * (dotProduct v1_u (xb 0)) ^ 2 + μt1_r * (dotProduct v2_u (xb 1)) ^ 2 +
      μt1_r * (dotProduct v3_u (xb 2)) ^ 2 + μt2_r * (dotProduct v4_u (xb 0)) ^ 2 +
      μt2_r * (dotProduct v5_u (xb 1)) ^ 2 + μt2_r * (dotProduct v6_u (xb 2)) ^ 2 := by
    rw [Fin.sum_univ_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, hv1_bkt, hv2_bkt, hv3_bkt, hv4_bkt, hv5_bkt, hv6_bkt]
  change |dotProduct x (S.mulVec x) - μ0_r * (dotProduct v0_u x) ^ 2 -
      ∑ m : Fin 6, (![μt1_r, μt1_r, μt1_r, μt2_r, μt2_r, μt2_r] m) *
        (dotProduct (![v1_u, v2_u, v3_u, v4_u, v5_u, v6_u] m) x) ^ 2| ≤ q_r * dotProduct x x
  rw [hsum7_S, hsum7_n, hv0_bkt, hsum6]
  have a0 := abs_le.mp hb0; have a1 := abs_le.mp hb1; have a2 := abs_le.mp hb2
  have a3 := abs_le.mp hb3; have a4 := abs_le.mp hb4; have a5 := abs_le.mp hb5; have a6 := abs_le.mp hb6
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Helper: conditional `foldl` accumulating zero whenever the condition is false on all elements. -/
lemma foldl_ite_zero {α : Type*} (cond : α → Bool) (f : α → ℤ) (l : List α)
    (h : ∀ e ∈ l, cond e = false) :
    l.foldl (fun acc e => if cond e then acc + f e else acc) 0 = 0 := by
  have hgen : ∀ (acc : ℤ) (l : List α), (∀ e ∈ l, cond e = false) →
      l.foldl (fun a e => if cond e then a + f e else a) acc = acc := by
    intro acc l; induction l generalizing acc with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hl
      have hx := hl x List.mem_cons_self
      simp only [List.foldl_cons, hx, Bool.false_eq_true, ↓reduceIte]
      exact ih acc fun e he => hl e (List.mem_cons_of_mem _ he)
  exact hgen 0 l h

/-- Helper: two vectors of opposite `G_S`-eigenvalues (`+1` vs `-1`) are orthogonal (`u ⬝ᵥ v = 0`). -/
lemma dotProduct_eq_zero_of_G_opp_eig {g : WSymmGeom} (P : WSymmGeomProps g)
    (u v : Fin g.χ × Fin g.χ → ℝ)
    (hu : ∀ p, u (P.flip p.1, P.flip p.2) = (1 : ℤ) * (P.sgn p.1 * P.sgn p.2) * u p)
    (hv : ∀ p, v (P.flip p.1, P.flip p.2) = ((-1 : ℤ) : ℝ) * (P.sgn p.1 * P.sgn p.2) * v p) :
    dotProduct u v = 0 := by
  let eG : Fin g.χ × Fin g.χ ≃ Fin g.χ × Fin g.χ :=
    ⟨fun p => (P.flip p.1, P.flip p.2), fun p => (P.flip p.1, P.flip p.2),
     fun p => Prod.ext (P.hflip_inv p.1) (P.hflip_inv p.2),
     fun p => Prod.ext (P.hflip_inv p.1) (P.hflip_inv p.2)⟩
  have hneg : dotProduct u v = -dotProduct u v := by
    calc dotProduct u v
        = ∑ p : Fin g.χ × Fin g.χ, u (P.flip p.1, P.flip p.2) * v (P.flip p.1, P.flip p.2) :=
          (Equiv.sum_comp eG (fun p : Fin g.χ × Fin g.χ => u p * v p)).symm
      _ = -∑ p : Fin g.χ × Fin g.χ, u p * v p := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hu p, hv p]
          have hs1 : P.sgn p.1 * P.sgn p.1 = 1 := by rw [← sq, P.hsgn_sq]
          have hs2 : P.sgn p.2 * P.sgn p.2 = 1 := by rw [← sq, P.hsgn_sq]
          simp only [Int.cast_one, Int.cast_neg]
          linear_combination -(u p * v p * (P.sgn p.2 * P.sgn p.2)) * hs1 - (u p * v p) * hs2
      _ = -dotProduct u v := rfl
  linarith

/-- Helper: general matrix element vanishing between opposite eigenvectors of a commuting signed involution `(P, σ)`. -/
lemma bilinear_eq_zero_of_opp_involution {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (P : ι → ι) (σ : ι → ℝ)
    (hPP : ∀ p, P (P p) = p) (hσ2 : ∀ p, (σ p) ^ 2 = 1)
    (hMP : ∀ p q, M (P p) (P q) = σ p * σ q * M p q)
    (u v : ι → ℝ)
    (hu : ∀ p, u (P p) = σ p * u p)
    (hv : ∀ p, v (P p) = -(σ p * v p)) :
    dotProduct u (M.mulVec v) = 0 := by
  let eP : ι ≃ ι := ⟨P, P, hPP, hPP⟩
  have hneg : dotProduct u (M.mulVec v) = -dotProduct u (M.mulVec v) := by
    calc dotProduct u (M.mulVec v)
        = ∑ p : ι, ∑ q : ι, u p * (M p q * v q) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ = ∑ p : ι, ∑ q : ι, u (P p) * (M (P p) (P q) * v (P q)) := by
            rw [← Equiv.sum_comp eP (fun p => ∑ q : ι, u p * (M p q * v q))]
            refine Finset.sum_congr rfl fun p _ =>
              (Equiv.sum_comp eP (fun q => u (P p) * (M (P p) q * v q))).symm
      _ = -∑ p : ι, ∑ q : ι, u p * (M p q * v q) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [hu p, hv q, hMP p q]
            have hp1 : σ p * σ p = 1 := by rw [← sq, hσ2 p]
            have hq1 : σ q * σ q = 1 := by rw [← sq, hσ2 q]
            linear_combination -(u p * M p q * v q * (σ q * σ q)) * hp1 - (u p * M p q * v q) * hq1
      _ = -dotProduct u (M.mulVec v) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  linarith

/-- Helper: inner product vanishing between opposite eigenvectors of a signed involution `(P, σ)`. -/
lemma dotProduct_eq_zero_of_opp_involution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → ι) (σ : ι → ℝ)
    (hPP : ∀ p, P (P p) = p) (hσ2 : ∀ p, (σ p) ^ 2 = 1)
    (u v : ι → ℝ)
    (hu : ∀ p, u (P p) = σ p * u p)
    (hv : ∀ p, v (P p) = -(σ p * v p)) :
    dotProduct u v = 0 := by
  have h1 := bilinear_eq_zero_of_opp_involution (1 : Matrix ι ι ℝ) P σ hPP hσ2
    (fun p q => by
      simp only [Matrix.one_apply]
      by_cases hpq : p = q
      · subst hpq; simp only [↓reduceIte, mul_one]; rw [← sq, hσ2 p]
      · have hne : P p ≠ P q := fun h => hpq (by rw [← hPP p, ← hPP q, h])
        simp [hpq, hne])
    u v hu hv
  simpa using h1

/-- Helper: opaque `6`-mode symmetry-separated quadratic bound for `B_S` on
`![v1, v2, v3, v4, v5, v6]` (all 15 cross-terms vanish via `U(1)` + `Σ` + `J_S`!). -/
lemma B_vneg6_quad_le {χ : ℕ} (h : Fin χ → ℤ) (B_S : Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ)
    (hB_symm : B_Sᵀ = B_S)
    (hB_u1 : ∀ p q, h p.1 - h p.2 ≠ h q.1 - h q.2 → B_S p q = 0)
    (v1 v2 v3 v4 v5 v6 : Fin χ × Fin χ → ℝ)
    (hv1_s : ∀ p, h p.1 ≠ h p.2 → v1 p = 0)
    (hv2_s : ∀ p, h p.1 - h p.2 ≠ 1 → v2 p = 0)
    (hv3_s : ∀ p, h p.1 - h p.2 ≠ -1 → v3 p = 0)
    (hv4_s : ∀ p, h p.1 ≠ h p.2 → v4 p = 0)
    (hv5_s : ∀ p, h p.1 - h p.2 ≠ 1 → v5 p = 0)
    (hv6_s : ∀ p, h p.1 - h p.2 ≠ -1 → v6 p = 0)
    (hB14 : dotProduct v1 (B_S.mulVec v4) = 0)
    (hB25 : dotProduct v2 (B_S.mulVec v5) = 0)
    (hB36 : dotProduct v3 (B_S.mulVec v6) = 0)
    {bt : ℝ} (hB1 : dotProduct v1 (B_S.mulVec v1) ≤ -bt)
    (hB2 : dotProduct v2 (B_S.mulVec v2) ≤ -bt)
    (hB3 : dotProduct v3 (B_S.mulVec v3) = dotProduct v2 (B_S.mulVec v2))
    (hB4 : dotProduct v4 (B_S.mulVec v4) ≤ -bt)
    (hB5 : dotProduct v5 (B_S.mulVec v5) ≤ -bt)
    (hB6 : dotProduct v6 (B_S.mulVec v6) = dotProduct v5 (B_S.mulVec v5))
    (α : Fin 6 → ℝ) :
    let v_neg : Fin 6 → (Fin χ × Fin χ → ℝ) := ![v1, v2, v3, v4, v5, v6]
    dotProduct (∑ m : Fin 6, α m • v_neg m) (B_S.mulVec (∑ m : Fin 6, α m • v_neg m)) ≤
      -bt * ∑ m : Fin 6, (α m) ^ 2 := by
  intro v_neg
  have hsym : ∀ u v : Fin χ × Fin χ → ℝ, dotProduct u (B_S.mulVec v) = dotProduct v (B_S.mulVec u) := fun u v => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB_symm, dotProduct_comm]
  have hdisj : ∀ (u v : Fin χ × Fin χ → ℝ) (d1 d2 : ℤ), d1 ≠ d2 →
      (∀ p, h p.1 - h p.2 ≠ d1 → u p = 0) → (∀ q, h q.1 - h q.2 ≠ d2 → v q = 0) →
      dotProduct u (B_S.mulVec v) = 0 := fun u v d1 d2 hne hu hv => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases hdh : h p.1 - h p.2 = h q.1 - h q.2
    · by_cases hp : h p.1 - h p.2 = d1
      · rw [hv q (by omega), mul_zero, mul_zero]
      · rw [hu p hp, zero_mul]
    · rw [hB_u1 p q hdh, zero_mul, mul_zero]
  let d : Fin 6 → ℤ := ![0, 1, -1, 0, 1, -1]
  have hv_supp : ∀ (m : Fin 6) (p : Fin χ × Fin χ), h p.1 - h p.2 ≠ d m → v_neg m p = 0 := by
    intro m p hp
    fin_cases m
    · exact hv1_s p (by simp [d] at hp; omega)
    · exact hv2_s p (by simpa [d] using hp)
    · exact hv3_s p (by simpa [d] using hp)
    · exact hv4_s p (by simp [d] at hp; omega)
    · exact hv5_s p (by simpa [d] using hp)
    · exact hv6_s p (by simpa [d] using hp)
  have hB_off : ∀ m m' : Fin 6, m ≠ m' → dotProduct (v_neg m) (B_S.mulVec (v_neg m')) = 0 := by
    intro m m' hne
    by_cases hd : d m = d m'
    · fin_cases m <;> fin_cases m'
      all_goals try exact absurd rfl hne
      all_goals try (exfalso; revert hd; decide)
      · exact hB14
      · exact hB25
      · exact hB36
      · exact (hsym _ _).trans hB14
      · exact (hsym _ _).trans hB25
      · exact (hsym _ _).trans hB36
    · exact hdisj (v_neg m) (v_neg m') (d m) (d m') hd (hv_supp m) (hv_supp m')
  have hexp : dotProduct (∑ m : Fin 6, α m • v_neg m) (B_S.mulVec (∑ m : Fin 6, α m • v_neg m)) =
      ∑ m : Fin 6, (α m) ^ 2 * dotProduct (v_neg m) (B_S.mulVec (v_neg m)) := by
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, sum_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single m]
    · ring
    · intro m' _ hne; rw [hB_off m' m hne]; ring
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [hexp, Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [v_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, hB3, hB6]
  nlinarith [sq_nonneg (α 0), sq_nonneg (α 1), sq_nonneg (α 2),
    sq_nonneg (α 3), sq_nonneg (α 4), sq_nonneg (α 5), hB1, hB2, hB4, hB5]

set_option maxHeartbeats 1500000 in
/-- **Master End-to-End `W`-Symmetric Block-Decomposed MPS Variational Theorem (`r_neg = 6`)**:
if `checkWSymmBlockMPSCert c = true`, then for **EVERY even `L ≥ c.L₀`**, there exists a real
Cartesian variational witness `ψ : Spin1Cfg L → ℝ` on concrete `H_spin1 L hn (D_num / c_den) rotI`
achieving energy per site `≤ -a_num / c_den`! -/
theorem exists_real_cart_rayleigh_of_wSymmBlockMPSCert (c : WSymmBlockMPSCert)
    (hchk : checkWSymmBlockMPSCert c = true) :
    ∀ {L : ℕ}, Even L → (hL_ge : c.L₀ ≤ L) →
      ∃ ψ : Spin1Cfg L → ℝ, 0 < dotProduct ψ ψ ∧
        dotProduct ψ ((H_spin1 L (by have := checkWSymmBlockMPSCert_L0_ge_4 hchk; omega)
          ((c.D_num : ℝ) / (c.c_den : ℝ)) rotI).mulVec ψ) +
          (((c.a_num : ℝ) / (c.c_den : ℝ)) * (L : ℝ)) * dotProduct ψ ψ ≤ 0 := by
  unfold checkWSymmBlockMPSCert at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hhdr, hCB_chk⟩, hmat_eqs⟩, heigs⟩, hblks⟩
  unfold checkWSymmHeader at hhdr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL0_4, hc_pos⟩, hqd_pos⟩, hqn_pos⟩,
    hμ0d_pos⟩, hμt1d_pos⟩, hμt2d_pos⟩, hε0d_pos⟩, hε0n_nn⟩, hεtd_pos⟩, hεtn_nn⟩,
    hb0d_pos⟩, hb0n_pos⟩, hb0ed_pos⟩, hb0en_pos⟩, hbtd_pos⟩, hbtn_nn⟩,
    hnBvd_pos⟩, hnBvn_nn⟩, hF2d_pos⟩, hF2n_nn⟩,
    hq_lt_μ0⟩, hμt1_le_t2⟩, hμt2_lt_nq⟩, hε0_lt_gap⟩, hεt_lt_gap⟩, hgeom_chk⟩
  let g := c.geom
  let P := wSymmGeomProps_of_check hgeom_chk
  let Am := matAOfArr g.χ g.A
  let w2 : Fin g.χ × Fin g.χ → ℝ := fun p => P.w p.1 * P.w p.2
  have hw2_pos : ∀ p, 0 < w2 p := fun p => mul_pos (P.hw_pos p.1) (P.hw_pos p.2)
  let D_r : ℝ := (c.D_num : ℝ) / (c.c_den : ℝ)
  let a_r : ℝ := (c.a_num : ℝ) / (c.c_den : ℝ)
  let S := simOfW w2 (T_mps Am)
  let B_S := simOfW w2 (B_shifted_symm Am D_r a_r)
  have hS_herm : S.IsHermitian := simOfW_isHermitian w2 hw2_pos (T_mps Am) P.hW_T
  have hB_symm : B_Sᵀ = B_S := by
    have hh := simOfW_isHermitian w2 hw2_pos (B_shifted_symm Am D_r a_r) (P.hW_B D_r a_r)
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have hc_r : (0 : ℝ) < (c.c_den : ℝ) := Int.cast_pos.mpr hc_pos
  have hqd_r : (0 : ℝ) < (c.q_den : ℝ) := Int.cast_pos.mpr hqd_pos
  have hμ0d_r : (0 : ℝ) < (c.μ0_den : ℝ) := Int.cast_pos.mpr hμ0d_pos
  have hμt1d_r : (0 : ℝ) < (c.μt1_den : ℝ) := Int.cast_pos.mpr hμt1d_pos
  have hμt2d_r : (0 : ℝ) < (c.μt2_den : ℝ) := Int.cast_pos.mpr hμt2d_pos
  have hε0d_r : (0 : ℝ) < (c.ε0_den : ℝ) := Int.cast_pos.mpr hε0d_pos
  have hεtd_r : (0 : ℝ) < (c.εt_den : ℝ) := Int.cast_pos.mpr hεtd_pos
  have hb0d_r : (0 : ℝ) < (c.b0_den : ℝ) := Int.cast_pos.mpr hb0d_pos
  have hb0ed_r : (0 : ℝ) < (c.b0eff_den : ℝ) := Int.cast_pos.mpr hb0ed_pos
  have hbtd_r : (0 : ℝ) < (c.bt_den : ℝ) := Int.cast_pos.mpr hbtd_pos
  have hnBvd_r : (0 : ℝ) < (c.normBv0_den : ℝ) := Int.cast_pos.mpr hnBvd_pos
  have hF2d_r : (0 : ℝ) < (c.F2_den : ℝ) := Int.cast_pos.mpr hF2d_pos
  let q_r : ℝ := (c.q_num : ℝ) / (c.q_den : ℝ)
  let μ0_r : ℝ := (c.μ0_num : ℝ) / (c.μ0_den : ℝ)
  let μt1_r : ℝ := (c.μt1_num : ℝ) / (c.μt1_den : ℝ)
  let μt2_r : ℝ := (c.μt2_num : ℝ) / (c.μt2_den : ℝ)
  let ε0_r : ℝ := (c.ε0_num : ℝ) / (c.ε0_den : ℝ)
  let εt_r : ℝ := (c.εt_num : ℝ) / (c.εt_den : ℝ)
  let b0_r : ℝ := (c.b0_num : ℝ) / (c.b0_den : ℝ)
  let b0e_r : ℝ := (c.b0eff_num : ℝ) / (c.b0eff_den : ℝ)
  let bt_r : ℝ := (c.bt_num : ℝ) / (c.bt_den : ℝ)
  let nBv_r : ℝ := (c.normBv0_num : ℝ) / (c.normBv0_den : ℝ)
  let CB_r : ℝ := (c.CB_num : ℝ) / (c.CB_den : ℝ)
  let F2_r : ℝ := (c.F2_num : ℝ) / (c.F2_den : ℝ)
  -- 1. `C_B` bound on `B_S`
  have hCB_op : ∀ x : Fin g.χ × Fin g.χ → ℝ, |dotProduct x (B_S.mulVec x)| ≤ CB_r * dotProduct x x :=
    simOfW_B_quad_le_of_checkCB hCB_chk P.w P.hw_pos (P.hW_B D_r a_r)
  have hCB_nn : 0 ≤ CB_r := by
    unfold checkCBFactorized at hCB_chk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hCB_chk
    have h1 : (0 : ℝ) ≤ (c.CB_num : ℝ) := Int.cast_nonneg hCB_chk.1.1.1.2
    exact div_nonneg h1 (Int.cast_pos.mpr hCB_chk.1.1.1.1.2).le
  -- 2. Unpack `checkWSymmMatEqs` and `checkWSymmEigs` and build normalized `v0_u .. v6_u`!
  unfold checkWSymmMatEqs at hmat_eqs
  simp only [Bool.and_eq_true] at hmat_eqs
  rcases hmat_eqs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP_chk, hV0_chk⟩, hV1_chk⟩, hV2_chk⟩, hV4_chk⟩, hV5_chk⟩,
    hTV0_chk⟩, hTV1_chk⟩, hTV2_chk⟩, hTV4_chk⟩, hTV5_chk⟩,
    hBV0_chk⟩, hBV1_chk⟩, hBV2_chk⟩, hBV4_chk⟩, hBV5_chk⟩
  unfold checkWSymmEigs at heigs
  simp only [forceInt_eq, Bool.and_eq_true, decide_eq_true_eq] at heigs
  rcases heigs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN0_pos, hN1_pos⟩, hN2_pos⟩, hN4_pos⟩, hN5_pos⟩,
    hv0_symm⟩, hv1_symm⟩, hv2_symm⟩, hv4_symm⟩, hv5_symm⟩,
    hrayT0⟩, hres0_chk⟩, hrest_chk⟩, hrayB0⟩, hrayB1⟩, hrayB2⟩, hrayB4⟩, hrayB5⟩, hnBv0_chk⟩,
    hpert0⟩, hpertt⟩, hF2_chk⟩, henv_chk⟩
  set V0 := c.V0; set V1 := c.V1; set V2 := c.V2; set V4 := c.V4; set V5 := c.V5
  set TV0 := c.TV0; set TV1 := c.TV1; set TV2 := c.TV2; set TV4 := c.TV4; set TV5 := c.TV5
  set BV0 := c.BV0; set BV1 := c.BV1; set BV2 := c.BV2; set BV4 := c.BV4; set BV5 := c.BV5
  have hV0_eq : vecOfMat2 g.χ V0 = vecOfMat2 g.χ (expandOrbVec32 g (k4OrbitList g 1 1) c.blk_0_pp.reps c.v0_blk) := by
    funext p; simp only [vecOfMat2, expandOrbVec32, get2_ofFn]; rw [get2_eq_of_checkEqArr2 hV0_chk p.1 p.2]
  have hV1_eq : vecOfMat2 g.χ V1 = vecOfMat2 g.χ (expandOrbVec32 g (k4OrbitList g 1 (-1)) c.blk_0_pm.reps c.v1_blk) := by
    funext p; simp only [vecOfMat2, expandOrbVec32, get2_ofFn]; rw [get2_eq_of_checkEqArr2 hV1_chk p.1 p.2]
  have hV2_eq : vecOfMat2 g.χ V2 = vecOfMat2 g.χ (expandOrbVec32 g (jOrbitList g (-1)) c.blk_2_m.reps c.v2_blk) := by
    funext p; simp only [vecOfMat2, expandOrbVec32, get2_ofFn]; rw [get2_eq_of_checkEqArr2 hV2_chk p.1 p.2]
  have hV4_eq : vecOfMat2 g.χ V4 = vecOfMat2 g.χ (expandOrbVec32 g (k4OrbitList g (-1) (-1)) c.blk_0_mm.reps c.v4_blk) := by
    funext p; simp only [vecOfMat2, expandOrbVec32, get2_ofFn]; rw [get2_eq_of_checkEqArr2 hV4_chk p.1 p.2]
  have hV5_eq : vecOfMat2 g.χ V5 = vecOfMat2 g.χ (expandOrbVec32 g (jOrbitList g 1) c.blk_2_p.reps c.v5_blk) := by
    funext p; simp only [vecOfMat2, expandOrbVec32, get2_ofFn]; rw [get2_eq_of_checkEqArr2 hV5_chk p.1 p.2]
  have hTV0_eq : vecOfMat2 g.χ TV0 = ((T_mps Am)ᵀ).mulVec (vecOfMat2 g.χ V0) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hTV0_chk p.1 p.2, applyTTransEntry_cast_real]
  have hTV1_eq : vecOfMat2 g.χ TV1 = ((T_mps Am)ᵀ).mulVec (vecOfMat2 g.χ V1) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hTV1_chk p.1 p.2, applyTTransEntry_cast_real]
  have hTV2_eq : vecOfMat2 g.χ TV2 = ((T_mps Am)ᵀ).mulVec (vecOfMat2 g.χ V2) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hTV2_chk p.1 p.2, applyTTransEntry_cast_real]
  have hTV4_eq : vecOfMat2 g.χ TV4 = ((T_mps Am)ᵀ).mulVec (vecOfMat2 g.χ V4) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hTV4_chk p.1 p.2, applyTTransEntry_cast_real]
  have hTV5_eq : vecOfMat2 g.χ TV5 = ((T_mps Am)ᵀ).mulVec (vecOfMat2 g.χ V5) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hTV5_chk p.1 p.2, applyTTransEntry_cast_real]
  have hBV0_eq : vecOfMat2 g.χ BV0 = (2 * (c.c_den : ℝ)) • ((B_shifted_symm Am D_r a_r)ᵀ).mulVec (vecOfMat2 g.χ V0) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hBV0_chk p.1 p.2, applyBTransFromPEntry_cast_real hP_chk _ _ _ hc_r.ne']
  have hBV1_eq : vecOfMat2 g.χ BV1 = (2 * (c.c_den : ℝ)) • ((B_shifted_symm Am D_r a_r)ᵀ).mulVec (vecOfMat2 g.χ V1) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hBV1_chk p.1 p.2, applyBTransFromPEntry_cast_real hP_chk _ _ _ hc_r.ne']
  have hBV2_eq : vecOfMat2 g.χ BV2 = (2 * (c.c_den : ℝ)) • ((B_shifted_symm Am D_r a_r)ᵀ).mulVec (vecOfMat2 g.χ V2) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hBV2_chk p.1 p.2, applyBTransFromPEntry_cast_real hP_chk _ _ _ hc_r.ne']
  have hBV4_eq : vecOfMat2 g.χ BV4 = (2 * (c.c_den : ℝ)) • ((B_shifted_symm Am D_r a_r)ᵀ).mulVec (vecOfMat2 g.χ V4) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hBV4_chk p.1 p.2, applyBTransFromPEntry_cast_real hP_chk _ _ _ hc_r.ne']
  have hBV5_eq : vecOfMat2 g.χ BV5 = (2 * (c.c_den : ℝ)) • ((B_shifted_symm Am D_r a_r)ᵀ).mulVec (vecOfMat2 g.χ V5) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hBV5_chk p.1 p.2, applyBTransFromPEntry_cast_real hP_chk _ _ _ hc_r.ne']
  set N0 : ℤ := wDot2 g.χ g.w_arr V0 V0
  set N1 : ℤ := wDot2 g.χ g.w_arr V1 V1
  set N2 : ℤ := wDot2 g.χ g.w_arr V2 V2
  set N4 : ℤ := wDot2 g.χ g.w_arr V4 V4
  set N5 : ℤ := wDot2 g.χ g.w_arr V5 V5
  have hN0_r : (0 : ℝ) < (N0 : ℝ) := Int.cast_pos.mpr hN0_pos
  have hN1_r : (0 : ℝ) < (N1 : ℝ) := Int.cast_pos.mpr hN1_pos
  have hN2_r : (0 : ℝ) < (N2 : ℝ) := Int.cast_pos.mpr hN2_pos
  have hN4_r : (0 : ℝ) < (N4 : ℝ) := Int.cast_pos.mpr hN4_pos
  have hN5_r : (0 : ℝ) < (N5 : ℝ) := Int.cast_pos.mpr hN5_pos
  let mkUnit : Array (Array ℤ) → ℤ → (Fin g.χ × Fin g.χ → ℝ) := fun V N p =>
    Real.sqrt (w2 p) * vecOfMat2 g.χ V p / Real.sqrt (N : ℝ)
  let v0_u := mkUnit V0 N0
  let v1_u := mkUnit V1 N1
  let v2_u := mkUnit V2 N2
  let v3_u : Fin g.χ × Fin g.χ → ℝ := fun p => v2_u (p.2, p.1)
  let v4_u := mkUnit V4 N4
  let v5_u := mkUnit V5 N5
  let v6_u : Fin g.χ × Fin g.χ → ℝ := fun p => v5_u (p.2, p.1)
  have hmk_unit : ∀ (V : Array (Array ℤ)) (N : ℤ), N = wDot2 g.χ g.w_arr V V → 0 < N →
      dotProduct (mkUnit V N) (mkUnit V N) = 1 := fun V N hNeq hNp => by
    have hNr : (0 : ℝ) < (N : ℝ) := Int.cast_pos.mpr hNp
    have hdot : dotProduct (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ V p)
        (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ V p) = (N : ℝ) := by
      rw [hNeq]; exact (wDot2_cast_real P V V).symm
    have h1 : dotProduct (mkUnit V N) (mkUnit V N) =
        dotProduct (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ V p)
          (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ V p) / Real.sqrt (N : ℝ) ^ 2 := by
      simp only [dotProduct, mkUnit, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [h1, hdot, Real.sq_sqrt hNr.le, div_self hNr.ne']
  have hv0_unit : dotProduct v0_u v0_u = 1 := hmk_unit V0 N0 rfl hN0_pos
  have hv1_unit : dotProduct v1_u v1_u = 1 := hmk_unit V1 N1 rfl hN1_pos
  have hv2_unit : dotProduct v2_u v2_u = 1 := hmk_unit V2 N2 rfl hN2_pos
  have hv4_unit : dotProduct v4_u v4_u = 1 := hmk_unit V4 N4 rfl hN4_pos
  have hv5_unit : dotProduct v5_u v5_u = 1 := hmk_unit V5 N5 rfl hN5_pos
  let eSig : Fin g.χ × Fin g.χ ≃ Fin g.χ × Fin g.χ :=
    ⟨fun p => (p.2, p.1), fun p => (p.2, p.1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  have hv3_unit : dotProduct v3_u v3_u = 1 := by
    have : dotProduct v3_u v3_u = dotProduct v2_u v2_u := Equiv.sum_comp eSig (fun p => v2_u p * v2_u p)
    rw [this, hv2_unit]
  have hv6_unit : dotProduct v6_u v6_u = 1 := by
    have : dotProduct v6_u v6_u = dotProduct v5_u v5_u := Equiv.sum_comp eSig (fun p => v5_u p * v5_u p)
    rw [this, hv5_unit]
  -- 3. Unpack `checkWSymmBlocks` for support proofs of `V0, V1, V2, V4, V5`
  have hblks_copy := hblks
  unfold checkWSymmBlocks at hblks_copy
  simp only [Bool.and_eq_true] at hblks_copy
  rcases hblks_copy with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcov_0pp, _⟩, ⟨hcov_0pm, _⟩⟩, _⟩, ⟨hcov_0mm, _⟩⟩,
    ⟨hcov_2p, _⟩⟩, ⟨hcov_2m, _⟩⟩, _⟩, _⟩, _⟩
  have hk4_pres_h : ∀ (τS τG : ℤ) (p : ℕ × ℕ) (e : (ℕ × ℕ) × ℤ × Bool),
      p.1 < g.χ → p.2 < g.χ → e ∈ k4OrbitList g τS τG p →
      get1 g.h_arr p.1 = get1 g.h_arr p.2 → get1 g.h_arr e.1.1 = get1 g.h_arr e.1.2 := by
    intro τS τG p e hp1 hp2 he hh
    let p1 : Fin g.χ := ⟨p.1, hp1⟩; let p2 : Fin g.χ := ⟨p.2, hp2⟩
    have hf1 : get1 g.h_arr (getNat g.flip_arr p.1) = -(get1 g.h_arr p.1 + 1) := by
      have := P.hh_flip p1; simpa [P.hh_eq, P.hflip_eq, p1] using this
    have hf2 : get1 g.h_arr (getNat g.flip_arr p.2) = -(get1 g.h_arr p.2 + 1) := by
      have := P.hh_flip p2; simpa [P.hh_eq, P.hflip_eq, p2] using this
    unfold k4OrbitList at he; simp only [List.mem_append, List.mem_singleton] at he
    rcases he with ((rfl | h2) | h3) | h4
    · exact hh
    · split_ifs at h2
      · simp at h2; rcases h2 with rfl; exact hh.symm
      · simp at h2
    · split_ifs at h3
      · simp at h3; rcases h3 with rfl; dsimp [gPair]; rw [hf1, hf2, hh]
      · simp at h3
    · split_ifs at h4
      · simp at h4; rcases h4 with rfl; dsimp [jPair]; rw [hf2, hf1, hh]
      · simp at h4
  have hj_pres_dh : ∀ (dh τ : ℤ) (p : ℕ × ℕ) (e : (ℕ × ℕ) × ℤ × Bool),
      p.1 < g.χ → p.2 < g.χ → e ∈ jOrbitList g τ p →
      get1 g.h_arr p.1 - get1 g.h_arr p.2 = dh → get1 g.h_arr e.1.1 - get1 g.h_arr e.1.2 = dh := by
    intro dh τ p e hp1 hp2 he hh
    let p1 : Fin g.χ := ⟨p.1, hp1⟩; let p2 : Fin g.χ := ⟨p.2, hp2⟩
    have hf1 : get1 g.h_arr (getNat g.flip_arr p.1) = -(get1 g.h_arr p.1 + 1) := by
      have := P.hh_flip p1; simpa [P.hh_eq, P.hflip_eq, p1] using this
    have hf2 : get1 g.h_arr (getNat g.flip_arr p.2) = -(get1 g.h_arr p.2 + 1) := by
      have := P.hh_flip p2; simpa [P.hh_eq, P.hflip_eq, p2] using this
    unfold jOrbitList at he; split_ifs at he
    · simp at he; rcases he with rfl; exact hh
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl; exact hh; dsimp [jPair]; rw [hf2, hf1]; omega
  have hmk_k4_supp : ∀ (τS τG : ℤ) (reps : Array (ℕ × ℕ)) (v_blk : Array ℤ) (V : Array (Array ℤ)) (N : ℤ),
      checkOrbitCoverage g.χ (k4Pred g τS τG) (k4OrbitList g τS τG) reps = true →
      vecOfMat2 g.χ V = vecOfMat2 g.χ (expandOrbVec32 g (k4OrbitList g τS τG) reps v_blk) →
      ∀ p : Fin g.χ × Fin g.χ, P.h p.1 ≠ P.h p.2 → mkUnit V N p = 0 := by
    intro τS τG reps v_blk V N hcov hVeq p hne
    have hvec0 : vecOfMat2 g.χ V p = 0 := by
      rw [hVeq]
      simp only [vecOfMat2, expandOrbVec32, expandOrbVec32Entry, get2_ofFn, sumIntBelow_cast_real]
      refine Finset.sum_eq_zero fun a _ => ?_
      unfold checkOrbitCoverage at hcov; simp only [Bool.and_eq_true] at hcov
      have ha := allBelow_eq_true.mp hcov.1.1 a
      simp only [Bool.and_eq_true, decide_eq_true_eq, k4Pred, beq_iff_eq] at ha
      have hz := foldl_ite_zero (fun e : (ℕ × ℕ) × ℤ × Bool => e.1 == (p.1.1, p.2.1))
        (fun e => e.2.1 * (if e.2.2 then pow2Int (Int.toNat (get1 g.h_arr (getRep reps a.1).1 +
          get1 g.h_arr (getRep reps a.1).2 + 6)) else 32) * get1 v_blk a.1)
        (k4OrbitList g τS τG (getRep reps a.1)) fun e he => by
          have hhe := hk4_pres_h τS τG _ e ha.1.1.1 ha.1.1.2 he ha.1.2.1.1.1
          exact beq_false_of_ne fun h => hne (by
            have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
            simp only at h1 h2; rw [P.hh_eq, P.hh_eq, ← h1, ← h2]; exact hhe)
      rw [hz, Int.cast_zero]
    simp [mkUnit, hvec0]
  have hmk_j1_supp : ∀ (τ : ℤ) (reps : Array (ℕ × ℕ)) (v_blk : Array ℤ) (V : Array (Array ℤ)) (N : ℤ),
      checkOrbitCoverage g.χ
        (fun p => decide (get1 g.h_arr p.1 - get1 g.h_arr p.2 == 1) &&
          decide (jPair g p != p || τ * pairSgnInt g p == 1))
        (jOrbitList g τ) reps = true →
      vecOfMat2 g.χ V = vecOfMat2 g.χ (expandOrbVec32 g (jOrbitList g τ) reps v_blk) →
      ∀ p : Fin g.χ × Fin g.χ, P.h p.1 - P.h p.2 ≠ 1 → mkUnit V N p = 0 := by
    intro τ reps v_blk V N hcov hVeq p hne
    have hvec0 : vecOfMat2 g.χ V p = 0 := by
      rw [hVeq]
      simp only [vecOfMat2, expandOrbVec32, expandOrbVec32Entry, get2_ofFn, sumIntBelow_cast_real]
      refine Finset.sum_eq_zero fun a _ => ?_
      unfold checkOrbitCoverage at hcov; simp only [Bool.and_eq_true] at hcov
      have ha := allBelow_eq_true.mp hcov.1.1 a
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
      have hz := foldl_ite_zero (fun e : (ℕ × ℕ) × ℤ × Bool => e.1 == (p.1.1, p.2.1))
        (fun e => e.2.1 * (if e.2.2 then pow2Int (Int.toNat (get1 g.h_arr (getRep reps a.1).1 +
          get1 g.h_arr (getRep reps a.1).2 + 6)) else 32) * get1 v_blk a.1)
        (jOrbitList g τ (getRep reps a.1)) fun e he => by
          have hhe := hj_pres_dh 1 τ _ e ha.1.1.1 ha.1.1.2 he ha.1.2.1
          exact beq_false_of_ne fun h => hne (by
            have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
            simp only at h1 h2; rw [P.hh_eq, P.hh_eq, ← h1, ← h2]; exact hhe)
      rw [hz, Int.cast_zero]
    simp [mkUnit, hvec0]
  have hv0_supp_h : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 ≠ P.h p.2 → v0_u p = 0 :=
    hmk_k4_supp 1 1 c.blk_0_pp.reps c.v0_blk V0 N0 hcov_0pp hV0_eq
  have hv1_supp_h : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 ≠ P.h p.2 → v1_u p = 0 :=
    hmk_k4_supp 1 (-1) c.blk_0_pm.reps c.v1_blk V1 N1 hcov_0pm hV1_eq
  have hv2_supp_dh : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 - P.h p.2 ≠ 1 → v2_u p = 0 :=
    hmk_j1_supp (-1) c.blk_2_m.reps c.v2_blk V2 N2 hcov_2m hV2_eq
  have hv3_supp_dh : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 - P.h p.2 ≠ -1 → v3_u p = 0 := fun p hne =>
    hv2_supp_dh (p.2, p.1) (by dsimp only; omega)
  have hv4_supp_h : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 ≠ P.h p.2 → v4_u p = 0 :=
    hmk_k4_supp (-1) (-1) c.blk_0_mm.reps c.v4_blk V4 N4 hcov_0mm hV4_eq
  have hv5_supp_dh : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 - P.h p.2 ≠ 1 → v5_u p = 0 :=
    hmk_j1_supp 1 c.blk_2_p.reps c.v5_blk V5 N5 hcov_2p hV5_eq
  have hv6_supp_dh : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 - P.h p.2 ≠ -1 → v6_u p = 0 := fun p hne =>
    hv5_supp_dh (p.2, p.1) (by dsimp only; omega)
  -- 4. Full rank-7 (`1 + 6`) deflated operator bound `hS_def`!
  have hS_def := checkWSymmBlocks_bound c P hblks hV0_eq hV1_eq hV2_eq hV4_eq hV5_eq
    hN0_pos hN1_pos hN2_pos hN4_pos hN5_pos hv0_symm hv1_symm hv2_symm hv4_symm hv5_symm
    hv0_supp_h hv1_supp_h hv2_supp_dh hv4_supp_h hv5_supp_dh
  -- 5. Orthonormality of `v0_u` and `v_neg = ![v1_u, v2_u, v3_u, v4_u, v5_u, v6_u]` + `B_S` cross-vanishing!
  let v_neg : Fin 6 → (Fin g.χ × Fin g.χ → ℝ) := ![v1_u, v2_u, v3_u, v4_u, v5_u, v6_u]
  let μ_neg : Fin 6 → ℝ := ![μt1_r, μt1_r, μt1_r, μt2_r, μt2_r, μt2_r]
  have hv0_eigs := vecSymmK4_sound P hv0_symm (Real.sqrt (N0 : ℝ))
  have hv1_eigs := vecSymmK4_sound P hv1_symm (Real.sqrt (N1 : ℝ))
  have hv2_eigs := vecSymmJ_sound P hv2_symm (Real.sqrt (N2 : ℝ))
  have hv4_eigs := vecSymmK4_sound P hv4_symm (Real.sqrt (N4 : ℝ))
  have hv5_eigs := vecSymmJ_sound P hv5_symm (Real.sqrt (N5 : ℝ))
  let Sig : Fin g.χ × Fin g.χ → Fin g.χ × Fin g.χ := fun p => (p.2, p.1)
  let J : Fin g.χ × Fin g.χ → Fin g.χ × Fin g.χ := fun p => (P.flip p.2, P.flip p.1)
  let σ : Fin g.χ × Fin g.χ → ℝ := fun p => P.sgn p.1 * P.sgn p.2
  have hSig2 : ∀ p, Sig (Sig p) = p := fun ⟨_, _⟩ => rfl
  have hJ2 : ∀ p, J (J p) = p := fun p => Prod.ext (P.hflip_inv p.1) (P.hflip_inv p.2)
  have hσ2 : ∀ p, (σ p) ^ 2 = 1 := fun p => by
    dsimp only [σ]; rw [mul_pow, P.hsgn_sq p.1, P.hsgn_sq p.2, one_mul]
  have hB_Sig : ∀ p q, B_S (Sig p) (Sig q) = 1 * 1 * B_S p q := fun p q => by
    simp only [one_mul, B_S, simOfW, w2, Sig, Matrix.of_apply, (T_and_B_sigma_inv Am D_r a_r p q).2,
      mul_comm (P.w p.2), mul_comm (P.w q.2)]
  have hB_J : ∀ p q, B_S (J p) (J q) = σ p * σ q * B_S p q := fun p q => by
    have h1 := hB_Sig (P.flip p.1, P.flip p.2) (P.flip q.1, P.flip q.2)
    simp only [one_mul, Sig] at h1
    dsimp only [J, σ]
    rw [h1]; exact P.hB_G D_r a_r p q
  have hv1_Sig : ∀ p, v1_u (Sig p) = 1 * v1_u p := fun p => by simpa [Sig, v1_u, mkUnit, w2] using hv1_eigs.1 p
  have hv4_Sig : ∀ p, v4_u (Sig p) = -(1 * v4_u p) := fun p => by
    have h := hv4_eigs.1 p; simp only [Int.cast_neg, Int.cast_one] at h; dsimp only [Sig, v4_u, mkUnit, w2]; linarith
  have hv5_J : ∀ p, v5_u (J p) = σ p * v5_u p := fun p => by simpa [J, σ, v5_u, mkUnit, w2] using hv5_eigs p
  have hv2_J : ∀ p, v2_u (J p) = -(σ p * v2_u p) := fun p => by
    have h := hv2_eigs p; simp only [Int.cast_neg, Int.cast_one] at h; dsimp only [J, σ, v2_u, mkUnit, w2]; linarith
  have hv6_J : ∀ p, v6_u (J p) = σ p * v6_u p := fun p => by
    dsimp only [v6_u, J, σ]
    have h := hv5_eigs (p.2, p.1); simp only [Int.cast_one, one_mul] at h
    dsimp only [v5_u, mkUnit, w2] at h ⊢; rw [mul_comm (P.sgn p.1)]; exact h
  have hv3_J : ∀ p, v3_u (J p) = -(σ p * v3_u p) := fun p => by
    dsimp only [v3_u, J, σ]
    have h := hv2_eigs (p.2, p.1); simp only [Int.cast_neg, Int.cast_one] at h
    dsimp only [v2_u, mkUnit, w2] at h ⊢; rw [mul_comm (P.sgn p.1)]; linarith
  have hv0_v1_orth : dotProduct v0_u v1_u = 0 :=
    dotProduct_eq_zero_of_G_opp_eig P v0_u v1_u hv0_eigs.2 hv1_eigs.2
  have hv0_v4_orth : dotProduct v0_u v4_u = 0 :=
    dotProduct_eq_zero_of_G_opp_eig P v0_u v4_u hv0_eigs.2 hv4_eigs.2
  have hv1_v4_orth : dotProduct v1_u v4_u = 0 :=
    dotProduct_eq_zero_of_opp_involution Sig (fun _ => 1) hSig2 (fun _ => by norm_num) v1_u v4_u hv1_Sig hv4_Sig
  have hv5_v2_orth : dotProduct v5_u v2_u = 0 :=
    dotProduct_eq_zero_of_opp_involution J σ hJ2 hσ2 v5_u v2_u hv5_J hv2_J
  have hv6_v3_orth : dotProduct v6_u v3_u = 0 :=
    dotProduct_eq_zero_of_opp_involution J σ hJ2 hσ2 v6_u v3_u hv6_J hv3_J
  have hB14 : dotProduct v1_u (B_S.mulVec v4_u) = 0 :=
    bilinear_eq_zero_of_opp_involution B_S Sig (fun _ => 1) hSig2 (fun _ => by norm_num) hB_Sig v1_u v4_u hv1_Sig hv4_Sig
  have hB25 : dotProduct v2_u (B_S.mulVec v5_u) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB_symm, dotProduct_comm]
    exact bilinear_eq_zero_of_opp_involution B_S J σ hJ2 hσ2 hB_J v5_u v2_u hv5_J hv2_J
  have hB36 : dotProduct v3_u (B_S.mulVec v6_u) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB_symm, dotProduct_comm]
    exact bilinear_eq_zero_of_opp_involution B_S J σ hJ2 hσ2 hB_J v6_u v3_u hv6_J hv3_J
  have hdot_disj : ∀ (u v : Fin g.χ × Fin g.χ → ℝ) (d1 d2 : ℤ), d1 ≠ d2 →
      (∀ p, P.h p.1 - P.h p.2 ≠ d1 → u p = 0) → (∀ p, P.h p.1 - P.h p.2 ≠ d2 → v p = 0) →
      dotProduct u v = 0 := fun u v d1 d2 hne hu hv => by
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : P.h p.1 - P.h p.2 = d1
    · rw [hv p (by omega), mul_zero]
    · rw [hu p hp, zero_mul]
  have hv0_s' : ∀ p, P.h p.1 - P.h p.2 ≠ 0 → v0_u p = 0 := fun p hp => hv0_supp_h p (by omega)
  have hv1_s' : ∀ p, P.h p.1 - P.h p.2 ≠ 0 → v1_u p = 0 := fun p hp => hv1_supp_h p (by omega)
  have hv4_s' : ∀ p, P.h p.1 - P.h p.2 ≠ 0 → v4_u p = 0 := fun p hp => hv4_supp_h p (by omega)
  have hv0_neg_orth : ∀ m : Fin 6, dotProduct v0_u (v_neg m) = 0 := by
    intro m; fin_cases m
    · exact hv0_v1_orth
    · exact hdot_disj _ _ 0 1 (by decide) hv0_s' hv2_supp_dh
    · exact hdot_disj _ _ 0 (-1) (by decide) hv0_s' hv3_supp_dh
    · exact hv0_v4_orth
    · exact hdot_disj _ _ 0 1 (by decide) hv0_s' hv5_supp_dh
    · exact hdot_disj _ _ 0 (-1) (by decide) hv0_s' hv6_supp_dh
  let dNeg : Fin 6 → ℤ := ![0, 1, -1, 0, 1, -1]
  have hvneg_supp : ∀ (m : Fin 6) (p : Fin g.χ × Fin g.χ), P.h p.1 - P.h p.2 ≠ dNeg m → v_neg m p = 0 := by
    intro m p hp
    fin_cases m
    · exact hv1_s' p (by simpa [dNeg] using hp)
    · exact hv2_supp_dh p (by simpa [dNeg] using hp)
    · exact hv3_supp_dh p (by simpa [dNeg] using hp)
    · exact hv4_s' p (by simpa [dNeg] using hp)
    · exact hv5_supp_dh p (by simpa [dNeg] using hp)
    · exact hv6_supp_dh p (by simpa [dNeg] using hp)
  have hvneg_orth : ∀ m m' : Fin 6, dotProduct (v_neg m) (v_neg m') = if m = m' then 1 else 0 := by
    intro m m'
    by_cases hEq : m = m'
    · subst hEq; simp only [↓reduceIte]
      fin_cases m
      · exact hv1_unit
      · exact hv2_unit
      · exact hv3_unit
      · exact hv4_unit
      · exact hv5_unit
      · exact hv6_unit
    · rw [ite_eq_right_iff.mpr fun h => False.elim (hEq h)]
      by_cases hd : dNeg m = dNeg m'
      · fin_cases m <;> fin_cases m'
        all_goals try exact absurd rfl hEq
        all_goals try (exfalso; revert hd; decide)
        · exact hv1_v4_orth
        · exact (dotProduct_comm _ _).trans hv5_v2_orth
        · exact (dotProduct_comm _ _).trans hv6_v3_orth
        · exact (dotProduct_comm _ _).trans hv1_v4_orth
        · exact hv5_v2_orth
        · exact hv6_v3_orth
      · exact hdot_disj (v_neg m) (v_neg m') (dNeg m) (dNeg m') hd (hvneg_supp m) (hvneg_supp m')
  -- 6. Operator action identities for `S.mulVec` and `B_S.mulVec` on `mkUnit V N`!
  have hS_act : ∀ (V TV : Array (Array ℤ)) (N : ℤ),
      vecOfMat2 g.χ TV = ((T_mps Am)ᵀ).mulVec (vecOfMat2 g.χ V) →
      S.mulVec (mkUnit V N) = fun p =>
        Real.sqrt (w2 p) * vecOfMat2 g.χ TV p / Real.sqrt (N : ℝ) := fun V TV N hTV => by
    have hlin : mkUnit V N = (1 / Real.sqrt (N : ℝ)) • fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ V p := by
      funext p; simp [mkUnit, div_eq_inv_mul]
    rw [hlin, Matrix.mulVec_smul]
    dsimp only [S, w2]
    rw [simOfW_mulVec_of_weighted P.w P.hw_pos (T_mps Am) P.hW_T]
    funext p
    have hp := congrFun hTV p
    simp only [Pi.smul_apply, smul_eq_mul] at hp ⊢
    rw [← hp]; ring
  have hB_act : ∀ (V BV : Array (Array ℤ)) (N : ℤ),
      vecOfMat2 g.χ BV = (2 * (c.c_den : ℝ)) • ((B_shifted_symm Am D_r a_r)ᵀ).mulVec (vecOfMat2 g.χ V) →
      B_S.mulVec (mkUnit V N) = fun p =>
        Real.sqrt (w2 p) * vecOfMat2 g.χ BV p /
          (2 * (c.c_den : ℝ) * Real.sqrt (N : ℝ)) := fun V BV N hBV => by
    have hlin : mkUnit V N = (1 / Real.sqrt (N : ℝ)) • fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ V p := by
      funext p; simp [mkUnit, div_eq_inv_mul]
    rw [hlin, Matrix.mulVec_smul]
    dsimp only [B_S, w2]
    rw [simOfW_mulVec_of_weighted P.w P.hw_pos (B_shifted_symm Am D_r a_r) (P.hW_B D_r a_r)]
    have h2c : (2 : ℝ) * (c.c_den : ℝ) ≠ 0 := by linarith
    funext p
    have hp := congrFun hBV p
    have hdiv : ((B_shifted_symm Am D_r a_r)ᵀ.mulVec (vecOfMat2 g.χ V)) p =
        vecOfMat2 g.χ BV p / (2 * (c.c_den : ℝ)) := by
      rw [hp]; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [h2c]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hdiv]; ring
  have hS_ray : ∀ (V TV : Array (Array ℤ)) (N : ℤ),
      vecOfMat2 g.χ TV = ((T_mps Am)ᵀ).mulVec (vecOfMat2 g.χ V) → 0 < N →
      dotProduct (mkUnit V N) (S.mulVec (mkUnit V N)) =
        (wDot2 g.χ g.w_arr V TV : ℝ) / (N : ℝ) := fun V TV N hTV hNp => by
    have hNr : (0 : ℝ) < (N : ℝ) := Int.cast_pos.mpr hNp
    rw [hS_act V TV N hTV, wDot2_cast_real P]
    simp only [dotProduct, mkUnit, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsn : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNr.le
    calc (Real.sqrt (w2 p) * vecOfMat2 g.χ V p / Real.sqrt (N : ℝ)) *
          (Real.sqrt (w2 p) * vecOfMat2 g.χ TV p / Real.sqrt (N : ℝ))
        = (Real.sqrt (w2 p) * vecOfMat2 g.χ V p) *
          (Real.sqrt (w2 p) * vecOfMat2 g.χ TV p) / Real.sqrt (N : ℝ) ^ 2 := by ring
      _ = _ := by rw [hsn]
  have hS_res : ∀ (V TV : Array (Array ℤ)) (N μn μd : ℤ),
      vecOfMat2 g.χ TV = ((T_mps Am)ᵀ).mulVec (vecOfMat2 g.χ V) → 0 < N → 0 < μd →
      dotProduct (S.mulVec (mkUnit V N) - ((μn : ℝ) / (μd : ℝ)) • mkUnit V N)
        (S.mulVec (mkUnit V N) - ((μn : ℝ) / (μd : ℝ)) • mkUnit V N) =
        (wResSq2 g.χ g.w_arr TV V μn μd : ℝ) / ((N : ℝ) * (μd : ℝ) ^ 2) :=
    fun V TV N μn μd hTV hNp hμp => by
      have hNr : (0 : ℝ) < (N : ℝ) := Int.cast_pos.mpr hNp
      have hμr : (0 : ℝ) < (μd : ℝ) := Int.cast_pos.mpr hμp
      rw [hS_act V TV N hTV, wResSq2_cast_real P]
      simp only [dotProduct, mkUnit, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hsn : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNr.le
      have hsn_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNr).ne'
      have hμ_ne : (μd : ℝ) ≠ 0 := hμr.ne'
      field_simp [hsn_ne, hμ_ne]
      rw [hsn]; ring
  have hB_ray : ∀ (V BV : Array (Array ℤ)) (N : ℤ),
      vecOfMat2 g.χ BV = (2 * (c.c_den : ℝ)) • ((B_shifted_symm Am D_r a_r)ᵀ).mulVec (vecOfMat2 g.χ V) → 0 < N →
      dotProduct (mkUnit V N) (B_S.mulVec (mkUnit V N)) =
        (wDot2 g.χ g.w_arr V BV : ℝ) /
          (2 * (c.c_den : ℝ) * (N : ℝ)) := fun V BV N hBV hNp => by
    have hNr : (0 : ℝ) < (N : ℝ) := Int.cast_pos.mpr hNp
    rw [hB_act V BV N hBV, wDot2_cast_real P]
    simp only [dotProduct, mkUnit, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsn : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNr.le
    have hsn_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNr).ne'
    have hc_ne : (c.c_den : ℝ) ≠ 0 := hc_r.ne'
    field_simp [hsn_ne, hc_ne]
    rw [hsn]; ring
  have hB_norm : dotProduct (B_S.mulVec v0_u) (B_S.mulVec v0_u) =
      (wDot2 g.χ g.w_arr BV0 BV0 : ℝ) /
        (4 * (c.c_den : ℝ) ^ 2 * (N0 : ℝ)) := by
    rw [show v0_u = mkUnit V0 N0 from rfl, hB_act V0 BV0 N0 hBV0_eq, wDot2_cast_real P BV0 BV0]
    simp only [dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsn : Real.sqrt (N0 : ℝ) ^ 2 = (N0 : ℝ) := Real.sq_sqrt hN0_r.le
    have hsn_ne : Real.sqrt (N0 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN0_r).ne'
    have hc_ne : (c.c_den : ℝ) ≠ 0 := hc_r.ne'
    field_simp [hsn_ne, hc_ne]
    rw [hsn]; ring
  -- 7. Translate integer & rational inequalities to `ℝ`!
  have hq_pos : 0 < q_r := div_pos (Int.cast_pos.mpr hqn_pos) hqd_r
  have hμ0_gt : q_r < μ0_r := by
    rw [div_lt_div_iff₀ hqd_r hμ0d_r]; exact_mod_cast hq_lt_μ0
  have hμt1_le : μt1_r ≤ μt2_r := by
    rw [div_le_div_iff₀ hμt1d_r hμt2d_r]; exact_mod_cast hμt1_le_t2
  have hμneg_le : ∀ m : Fin 6, μ_neg m ≤ μt2_r := fun m => by
    fin_cases m <;> dsimp only [μ_neg]
    all_goals first | exact hμt1_le | exact le_rfl
  have hμt2_lt : μt2_r < -q_r := by
    have h1 : (c.μt2_num : ℝ) * (c.q_den : ℝ) < -(c.q_num : ℝ) * (c.μt2_den : ℝ) := by exact_mod_cast hμt2_lt_nq
    dsimp only [μt2_r, q_r]; rw [← neg_div, div_lt_div_iff₀ hμt2d_r hqd_r]; linarith
  have hε0_nn : 0 ≤ ε0_r := div_nonneg (Int.cast_nonneg hε0n_nn) hε0d_r.le
  have hεt_nn : 0 ≤ εt_r := div_nonneg (Int.cast_nonneg hεtn_nn) hεtd_r.le
  have hε0_lt : ε0_r < μ0_r - q_r := by
    have h1 : (c.ε0_num : ℝ) * (c.μ0_den : ℝ) * (c.q_den : ℝ) <
        ((c.μ0_num : ℝ) * (c.q_den : ℝ) - (c.q_num : ℝ) * (c.μ0_den : ℝ)) * (c.ε0_den : ℝ) := by
      exact_mod_cast hε0_lt_gap
    dsimp only [ε0_r, μ0_r, q_r]
    rw [div_sub_div _ _ hμ0d_r.ne' hqd_r.ne', div_lt_div_iff₀ hε0d_r (mul_pos hμ0d_r hqd_r)]
    linarith
  have hεt_lt : εt_r < (-μt2_r) - q_r := by
    have h1 : (c.εt_num : ℝ) * (c.μt2_den : ℝ) * (c.q_den : ℝ) <
        (-(c.μt2_num : ℝ) * (c.q_den : ℝ) - (c.q_num : ℝ) * (c.μt2_den : ℝ)) * (c.εt_den : ℝ) := by
      exact_mod_cast hεt_lt_gap
    dsimp only [εt_r, μt2_r, q_r]
    rw [← neg_div, div_sub_div _ _ hμt2d_r.ne' hqd_r.ne', div_lt_div_iff₀ hεtd_r (mul_pos hμt2d_r hqd_r)]
    linarith
  have hb0_pos : 0 < b0_r := div_pos (Int.cast_pos.mpr hb0n_pos) hb0d_r
  have hb0e_pos : 0 < b0e_r := div_pos (Int.cast_pos.mpr hb0en_pos) hb0ed_r
  have hbt_nn : 0 ≤ bt_r := div_nonneg (Int.cast_nonneg hbtn_nn) hbtd_r.le
  have hnBv_nn : 0 ≤ nBv_r := div_nonneg (Int.cast_nonneg hnBvn_nn) hnBvd_r.le
  have hF2_nn : 0 ≤ F2_r := div_nonneg (Int.cast_nonneg hF2n_nn) hF2d_r.le
  have hv0_ray_ge : μ0_r ≤ dotProduct v0_u (S.mulVec v0_u) := by
    rw [show v0_u = mkUnit V0 N0 from rfl, hS_ray V0 TV0 N0 hTV0_eq hN0_pos]
    rw [div_le_div_iff₀ hμ0d_r hN0_r]
    have hc : ((c.μ0_num * N0 : ℤ) : ℝ) ≤ ((c.μ0_den * wDot2 g.χ g.w_arr V0 TV0 : ℤ) : ℝ) :=
      Int.cast_le.mpr hrayT0
    simp only [Int.cast_mul] at hc; linarith
  have hr0 : dotProduct (S.mulVec v0_u - μ0_r • v0_u) (S.mulVec v0_u - μ0_r • v0_u) ≤ ε0_r ^ 2 := by
    rw [show v0_u = mkUnit V0 N0 from rfl, hS_res V0 TV0 N0 c.μ0_num c.μ0_den hTV0_eq hN0_pos hμ0d_pos]
    dsimp only [ε0_r]; rw [div_pow, div_le_div_iff₀ (mul_pos hN0_r (sq_pos_of_pos hμ0d_r)) (sq_pos_of_pos hε0d_r)]
    have hc := Int.cast_le (R := ℝ).mpr hres0_chk
    simp only [Int.cast_mul] at hc; linarith only [hc]
  have hS_Sig_r : ∀ p q, S p q = S (p.2, p.1) (q.2, q.1) := fun p q => by
    dsimp only [S, simOfW, w2]
    rw [Matrix.of_apply, Matrix.of_apply, (T_and_B_sigma_inv Am 0 0 p q).1, mul_comm (P.w p.2), mul_comm (P.w q.2)]
  have hS_res_v3 : dotProduct (S.mulVec v3_u - μt1_r • v3_u) (S.mulVec v3_u - μt1_r • v3_u) =
      dotProduct (S.mulVec v2_u - μt1_r • v2_u) (S.mulVec v2_u - μt1_r • v2_u) :=
    sigma_inv_res_eq S hS_Sig_r μt1_r v2_u
  have hS_res_v6 : dotProduct (S.mulVec v6_u - μt2_r • v6_u) (S.mulVec v6_u - μt2_r • v6_u) =
      dotProduct (S.mulVec v5_u - μt2_r • v5_u) (S.mulVec v5_u - μt2_r • v5_u) :=
    sigma_inv_res_eq S hS_Sig_r μt2_r v5_u
  have hrt : ∑ m : Fin 6,
      dotProduct (S.mulVec (v_neg m) - μ_neg m • v_neg m) (S.mulVec (v_neg m) - μ_neg m • v_neg m) ≤ εt_r ^ 2 := by
    rw [Fin.sum_univ_six]
    simp only [v_neg, μ_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, hS_res_v3, hS_res_v6]
    rw [show v1_u = mkUnit V1 N1 from rfl, show v2_u = mkUnit V2 N2 from rfl,
      show v4_u = mkUnit V4 N4 from rfl, show v5_u = mkUnit V5 N5 from rfl,
      hS_res V1 TV1 N1 c.μt1_num c.μt1_den hTV1_eq hN1_pos hμt1d_pos,
      hS_res V2 TV2 N2 c.μt1_num c.μt1_den hTV2_eq hN2_pos hμt1d_pos,
      hS_res V4 TV4 N4 c.μt2_num c.μt2_den hTV4_eq hN4_pos hμt2d_pos,
      hS_res V5 TV5 N5 c.μt2_num c.μt2_den hTV5_eq hN5_pos hμt2d_pos]
    have hq_cast := Rat.cast_le (K := ℝ).mpr hrest_chk
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast, Rat.cast_ofNat] at hq_cast
    dsimp only [εt_r]; linarith only [hq_cast]
  have hB_v0 : dotProduct v0_u (B_S.mulVec v0_u) ≤ -b0_r := by
    rw [show v0_u = mkUnit V0 N0 from rfl, hB_ray V0 BV0 N0 hBV0_eq hN0_pos]
    dsimp only [b0_r]; rw [← neg_div, div_le_div_iff₀ (by positivity) hb0d_r]
    have hc := Int.cast_le (R := ℝ).mpr hrayB0
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at hc; linarith only [hc]
  have hB_v1 : dotProduct v1_u (B_S.mulVec v1_u) ≤ -bt_r := by
    rw [show v1_u = mkUnit V1 N1 from rfl, hB_ray V1 BV1 N1 hBV1_eq hN1_pos]
    dsimp only [bt_r]; rw [← neg_div, div_le_div_iff₀ (by positivity) hbtd_r]
    have hc := Int.cast_le (R := ℝ).mpr hrayB1
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at hc; linarith only [hc]
  have hB_v2 : dotProduct v2_u (B_S.mulVec v2_u) ≤ -bt_r := by
    rw [show v2_u = mkUnit V2 N2 from rfl, hB_ray V2 BV2 N2 hBV2_eq hN2_pos]
    dsimp only [bt_r]; rw [← neg_div, div_le_div_iff₀ (by positivity) hbtd_r]
    have hc := Int.cast_le (R := ℝ).mpr hrayB2
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at hc; linarith only [hc]
  have hB_v4 : dotProduct v4_u (B_S.mulVec v4_u) ≤ -bt_r := by
    rw [show v4_u = mkUnit V4 N4 from rfl, hB_ray V4 BV4 N4 hBV4_eq hN4_pos]
    dsimp only [bt_r]; rw [← neg_div, div_le_div_iff₀ (by positivity) hbtd_r]
    have hc := Int.cast_le (R := ℝ).mpr hrayB4
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at hc; linarith only [hc]
  have hB_v5 : dotProduct v5_u (B_S.mulVec v5_u) ≤ -bt_r := by
    rw [show v5_u = mkUnit V5 N5 from rfl, hB_ray V5 BV5 N5 hBV5_eq hN5_pos]
    dsimp only [bt_r]; rw [← neg_div, div_le_div_iff₀ (by positivity) hbtd_r]
    have hc := Int.cast_le (R := ℝ).mpr hrayB5
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at hc; linarith only [hc]
  have hB_Sig_r : ∀ p q, B_S p q = B_S (p.2, p.1) (q.2, q.1) := fun p q => by
    dsimp only [B_S, simOfW, w2]
    rw [Matrix.of_apply, Matrix.of_apply, (T_and_B_sigma_inv Am D_r a_r p q).2, mul_comm (P.w p.2), mul_comm (P.w q.2)]
  have hB_v3 : dotProduct v3_u (B_S.mulVec v3_u) = dotProduct v2_u (B_S.mulVec v2_u) :=
    sigma_inv_quad_eq B_S hB_Sig_r v2_u
  have hB_v6 : dotProduct v6_u (B_S.mulVec v6_u) = dotProduct v5_u (B_S.mulVec v5_u) :=
    sigma_inv_quad_eq B_S hB_Sig_r v5_u
  have hB_vneg : ∀ α : Fin 6 → ℝ,
      dotProduct (∑ m : Fin 6, α m • v_neg m) (B_S.mulVec (∑ m : Fin 6, α m • v_neg m)) ≤
        -bt_r * ∑ m : Fin 6, (α m) ^ 2 := fun α =>
    B_vneg6_quad_le P.h B_S hB_symm
      (fun p q hdh => by dsimp only [B_S, simOfW]; rw [Matrix.of_apply, P.hB_u1 D_r a_r p q hdh, zero_mul])
      v1_u v2_u v3_u v4_u v5_u v6_u
      hv1_supp_h hv2_supp_dh hv3_supp_dh hv4_supp_h hv5_supp_dh hv6_supp_dh
      hB14 hB25 hB36 hB_v1 hB_v2 hB_v3 hB_v4 hB_v5 hB_v6 α
  have hBv0_norm : dotProduct (B_S.mulVec v0_u) (B_S.mulVec v0_u) ≤ nBv_r ^ 2 := by
    rw [hB_norm]; dsimp only [nBv_r]
    rw [div_pow, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hnBvd_r)]
    have hc := Int.cast_le (R := ℝ).mpr hnBv0_chk
    simp only [Int.cast_mul, Int.cast_ofNat] at hc; linarith only [hc]
  have hB_v0_eff :
      let δ_0 := ε0_r / (μ0_r - q_r)
      2 * δ_0 * nBv_r + δ_0 ^ 2 * (CB_r + b0_r) ≤ b0_r - b0e_r := by
    have hq_cast := Rat.cast_le (K := ℝ).mpr hpert0
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_intCast, Rat.cast_ofNat] using hq_cast
  have hB_vneg_neg :
      let δ_t := εt_r / ((-μt2_r) - εt_r - q_r)
      (6 : ℕ) = 0 ∨ (1 - δ_t ^ 2) * (-bt_r) + (2 * δ_t + δ_t ^ 2) * CB_r ≤ 0 := by
    right
    have hq_cast := Rat.cast_le (K := ℝ).mpr hpertt
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hq_cast
  have hF2_le : Matrix.trace (S * S) - μ0_r ^ 2 - (6 : ℝ) * ((-μt2_r) - εt_r) ^ 2 ≤ F2_r := by
    have htr : Matrix.trace (S * S) = (traceT2Int g.χ g.A : ℝ) := by
      rw [traceT2Int_cast_real]
      dsimp only [S]
      rw [simOfW_mul w2 hw2_pos, trace_simOfW w2 hw2_pos]
    rw [htr]
    have hq_cast := Rat.cast_le (K := ℝ).mpr hF2_chk
    simpa only [Rat.cast_sub, Rat.cast_neg, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_intCast, Rat.cast_ofNat] using hq_cast
  have henv : CB_r * F2_r * q_r ^ (c.L₀ - 4) ≤ b0e_r * μ0_r ^ (c.L₀ - 2) := by
    have hq_cast := Rat.cast_le (K := ℝ).mpr henv_chk
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast] using hq_cast
  -- 8. Apply master multi-level spectral-envelope theorem (`r_neg = 6`) + lift to concrete `H_spin1`!
  intro L hL_even hL_ge
  have hspec := symm_spectral_envelope_even_multi hS_herm B_S hCB_nn hCB_op hq_pos hμ0_gt hμt2_lt
    v0_u hv0_unit μ_neg hμneg_le v_neg hvneg_orth hv0_neg_orth hS_def hv0_ray_ge hε0_nn hε0_lt hr0 hB_symm
    hBv0_norm hnBv_nn hB_v0 hb0_pos hb0e_pos hB_v0_eff hεt_nn hεt_lt hrt hbt_nn hB_vneg
    hB_vneg_neg hL0_4 hF2_nn hF2_le henv hL_even hL_ge
  have hL3 : 3 ≤ L := by omega
  have hnorm_T : 0 < Matrix.trace ((T_mps Am) ^ L) := by
    rw [← trace_simOfW w2 hw2_pos, ← simOfW_pow w2 hw2_pos]; exact hspec.1
  have henergy_T : Matrix.trace (B_shifted Am D_r a_r * (T_mps Am) ^ (L - 2)) ≤ 0 := by
    rw [← trace_B_shifted_symm_eq Am D_r a_r (L - 2), ← trace_simOfW w2 hw2_pos,
      ← simOfW_mul w2 hw2_pos, ← simOfW_pow w2 hw2_pos]
    exact hspec.2
  exact exists_real_cart_rayleigh_of_mps_trace hL3 Am D_r a_r hnorm_T henergy_T

end HaldaneMacroBand.MPSBlockCheckers
