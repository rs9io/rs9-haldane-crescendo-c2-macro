import Mathlib.Tactic
import PurityBootstrap.Spin1PhysicalGap
import PurityBootstrap.CandidateA.Certificate
import HaldaneMacroBand.ConvexTLC

/-!
# Pure-Kernel Direct-Convexity Affine-in-`t` `D₄` Interval Filter & Uniform Haldane Gap Engine

Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)
Date: 2 December 2026

Zero-transcendental (`ZERO Real.log`, `ZERO Real.exp` in the filter checker!), pure-kernel
(`decide +kernel`, zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`)
continuous-interval certification engine for the physical spin-1 Haldane chain `H_spin1 L _ D rotI`
at uniform two-temperature pair `(b₁, b₂) = (14, 22)`:

1. **Affine Sandwich (`Z_spin1_affine_sandwich`)**:
   On any sub-interval `[t_lo, t_hi] ⊆ [0, 1]` of a chord `[D0, D1]` with affine shift
   `a(D) = a0 + a1 * D`, combines `ConvexTLC.Z_spin1_chord_le` (upper bound) and
   `ConvexTLC.Z_spin1_lower_tangent` (left/right lower tangent or `0`) into an **exact affine-in-`s`**
   enclosure `(1 - s) * L_0 + s * L_1 ≤ Z_spin1(D) ≤ (1 - s) * U_0 + s * U_1` for all `s ∈ [0, 1]`.
2. **One-Sided Affine Degree-14 Polynomial Filter (`checkRay14Affine`, `polynomial_filter14_affine_tsum`)**:
   Because every sector moment `M_sec(d, s)` is sandwiched between affine functions of `s`, any
   degree-14 polynomial `F(x) = x^4 (∑_{i=0}^5 q_i x^i)^2` satisfies
   `∑_i F(λ_i(s)) ≤ max(B(t_lo), B(t_hi)) < F(sign * cap)` simultaneously for **every real `s ∈ [0, 1]`**
   just by checking the TWO rational endpoints `t_lo` and `t_hi`!
3. **Temperature Transfer `(14 → 22)` (`temp_transfer_14_22`)**:
   Uses the clean reduced exponent `(U_112 - 1)^11 ≤ R^7` (`22 / 14 = 11 / 7`)!
4. **Master Sub-Chord Theorem (`subchord_physical_spin1_gap_896`) & Chord Stitching (`chord_physical_spin1_gap_896`)**:
   Given ONLY endpoint enclosures on `Z_spin1` and `Z_V_spin1` at `D0` and `D1`, ONE fixed nonzero
   `L = 112` trial vector `ψ` certified at the two chord endpoints `D0, D1`, and `checkSubChordD4 cert = true`,
   proves that for **every real `D ∈ [D_lo, D_hi]`** and **every even ring `L ≥ 896`**, the concrete
   `3^L × 3^L` Hamiltonian `H_spin1 L _ D rotI` has a unique ground state and uniform spectral gap
   `γ_L > Real.log 20 / 352 ≈ 0.0085106`!
-/

namespace HaldaneMacroBand.D4IntervalFilter

open scoped BigOperators Matrix
open Matrix PurityBootstrap PurityBootstrap.Spin1Hamiltonian PurityBootstrap.Spin1Transfer
open PurityBootstrap.Spin1PhysicalGap PurityBootstrap.ExactCertificates PurityBootstrap.MomentInit
open PurityBootstrap.CandidateA HaldaneMacroBand.ConvexTLC

/-! ## Section 1: Endpoint Enclosures & Exact Rational Affine Sandwich -/

/-- Exact rational lower/upper enclosure of `(Z, Z_V)` for one `(n, seam, b)` at a single anchor. -/
structure AnchorEntry where
  zLo : ℚ
  zHi : ℚ
  vLo : ℚ
  vHi : ℚ
  deriving Repr, DecidableEq

/-- Seam selector matching `PurityBootstrap.Spin1Transfer.spin1_D4_sector_moments`:
`0 = rotI`, `1 = rotZ`, `2 = rotX`, `3 = rotF`. -/
def seamMat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => rotI
  | 1 => rotZ
  | 2 => rotX
  | 3 => rotF

/-- Table of 44 entries `(n = 4..14, seam = 0..3)` at one anchor and one temperature `b`. -/
abbrev AnchorTable := List (List AnchorEntry)

def getEntry (tbl : AnchorTable) (n : ℕ) (g : Fin 4) : AnchorEntry :=
  (tbl.getD (n - 4) []).getD g.val ⟨0, 0, 0, 0⟩

/-- Lower-bound tag chosen per `(n, seam, b)` on `[t_lo, t_hi]`:
`0` = left lower tangent at `D0`, `1` = right lower tangent at `D1`, `2` = constant `0`. -/
abbrev SideTable := List (List Nat)

def getSide (st : SideTable) (n : ℕ) (g : Fin 4) : Nat :=
  (st.getD (n - 4) []).getD g.val 2

/-- Computes exact rational affine lower/upper endpoint pair `((L0, U0), (L1, U1))` at `t_lo, t_hi`
from anchor tables `tbl0` (at `D0`) and `tbl1` (at `D1`) for `(n, g, b)`. -/
def affineEntryBounds (D0 D1 a1 tLo tHi : ℚ) (b n : ℕ) (e0 e1 : AnchorEntry) (side : Nat) :
    (ℚ × ℚ) × (ℚ × ℚ) :=
  let dD : ℚ := D1 - D0
  let u0 : ℚ := (1 - tLo) * e0.zHi + tLo * e1.zHi
  let u1 : ℚ := (1 - tHi) * e0.zHi + tHi * e1.zHi
  let (l0, l1) : ℚ × ℚ :=
    if side = 0 then
      -- Left lower tangent: (1 - t * b * dD * a1 * n) * Z(D0) - t * b * dD * Z_V(D0)
      let c0 := 1 - tLo * (b : ℚ) * dD * a1 * (n : ℚ)
      let c1 := 1 - tHi * (b : ℚ) * dD * a1 * (n : ℚ)
      if 0 ≤ c0 ∧ 0 ≤ c1 then
        (c0 * e0.zLo - tLo * (b : ℚ) * dD * e0.vHi,
         c1 * e0.zLo - tHi * (b : ℚ) * dD * e0.vHi)
      else (0, 0)
    else if side = 1 then
      -- Right lower tangent: (1 + (1-t) * b * dD * a1 * n) * Z(D1) + (1-t) * b * dD * Z_V(D1)
      let c0 := 1 + (1 - tLo) * (b : ℚ) * dD * a1 * (n : ℚ)
      let c1 := 1 + (1 - tHi) * (b : ℚ) * dD * a1 * (n : ℚ)
      if 0 ≤ c0 ∧ 0 ≤ c1 then
        (c0 * e1.zLo + (1 - tLo) * (b : ℚ) * dD * e1.vLo,
         c1 * e1.zLo + (1 - tHi) * (b : ℚ) * dD * e1.vLo)
      else if c0 ≤ 0 ∧ c1 ≤ 0 then
        (c0 * e1.zHi + (1 - tLo) * (b : ℚ) * dD * e1.vLo,
         c1 * e1.zHi + (1 - tHi) * (b : ℚ) * dD * e1.vLo)
      else
        -- Safe sign-crossing affine lower bound (c0 <= 0 <= c1 since a1 <= 0 or general min(0,c0,c1))
        let cmin := min 0 (min c0 c1)
        let err := cmin * (e1.zHi - e1.zLo)
        (c0 * e1.zLo + err + (1 - tLo) * (b : ℚ) * dD * e1.vLo,
         c1 * e1.zLo + err + (1 - tHi) * (b : ℚ) * dD * e1.vLo)
    else (0, 0)
  ((l0, u0), (l1, u1))

/-- Exact `D₄` character projection weights `(wI, wZ, wX, wF)` for sectors `0=A1, 1=B, 2=A2, 3=E`,
matching `spin1_D4_sector_moments`:
- `Z_I = M0 + 2 M1 + M2 + 2 M3`
- `Z_Z = M0 + 2 M1 + M2 - 2 M3`
- `Z_X = M0 - M2`
- `Z_F = M0 - 2 M1 + M2`
Inverting:
- `M0 (A1) = (1/8) Z_I + (1/8) Z_Z + (1/2) Z_X + (1/4) Z_F`
- `M1 (B)  = (1/8) Z_I + (1/8) Z_Z + 0     Z_X - (1/4) Z_F`
- `M2 (A2) = (1/8) Z_I + (1/8) Z_Z - (1/2) Z_X + (1/4) Z_F`
- `M3 (E)  = (1/4) Z_I - (1/4) Z_Z + 0     Z_X + 0     Z_F` -/
def d4Weight (sec : Fin 4) (g : Fin 4) : ℚ :=
  match sec, g with
  | 0, 0 => 1 / 8 | 0, 1 => 1 / 8 | 0, 2 =>  1 / 2 | 0, 3 =>  1 / 4
  | 1, 0 => 1 / 8 | 1, 1 => 1 / 8 | 1, 2 =>  0     | 1, 3 => -1 / 4
  | 2, 0 => 1 / 8 | 2, 1 => 1 / 8 | 2, 2 => -1 / 2 | 2, 3 =>  1 / 4
  | 3, 0 => 1 / 4 | 3, 1 => -1 / 4 | 3, 2 => 0     | 3, 3 =>  0

/-- Affine lower/upper moment bounds `((MLo0, MHi0), (MLo1, MHi1))` on sector `sec`, degree `d ∈ [4..14]`. -/
def sectorAffineBounds (D0 D1 a1 tLo tHi : ℚ) (b : ℕ)
    (tbl0 tbl1 : AnchorTable) (sides : SideTable) (sec : Fin 4) (d : ℕ) :
    (ℚ × ℚ) × (ℚ × ℚ) :=
  if d < 4 ∨ 14 < d then ((0, 0), (0, 0))
  else
    let step (acc : (ℚ × ℚ) × (ℚ × ℚ)) (g : Fin 4) : (ℚ × ℚ) × (ℚ × ℚ) :=
      let w := d4Weight sec g
      let ((l0, u0), (l1, u1)) := affineEntryBounds D0 D1 a1 tLo tHi b d
        (getEntry tbl0 d g) (getEntry tbl1 d g) (getSide sides d g)
      if 0 ≤ w then
        ((acc.1.1 + w * l0, acc.1.2 + w * u0), (acc.2.1 + w * l1, acc.2.2 + w * u1))
      else
        ((acc.1.1 + w * u0, acc.1.2 + w * l0), (acc.2.1 + w * u1, acc.2.2 + w * l1))
    List.foldl step ((0, 0), (0, 0)) [0, 1, 2, 3]

/-- Exact one-sided affine filter upper bounds `(B0, B1)` at endpoints `tLo` and `tHi`. -/
def filter14AffineUpper (D0 D1 a1 tLo tHi : ℚ) (b : ℕ)
    (tbl0 tbl1 : AnchorTable) (sides : SideTable) (sec : Fin 4) (coeffs : List ℤ) : ℚ × ℚ :=
  (List.range 15).foldl (fun acc d =>
    let c : ℤ := coeffs.getD d 0
    if c = 0 then acc
    else
      let ((ml0, mh0), (ml1, mh1)) := sectorAffineBounds D0 D1 a1 tLo tHi b tbl0 tbl1 sides sec d
      if 0 ≤ c then
        (acc.1 + (c : ℚ) * mh0, acc.2 + (c : ℚ) * mh1)
      else
        (acc.1 + (c : ℚ) * ml0, acc.2 + (c : ℚ) * ml1)) (0, 0)

/-- Pure-kernel Boolean verifier for one affine degree-14 ray `(sign, cap, q)` on `[tLo, tHi]`. -/
def checkRay14Affine (D0 D1 a1 tLo tHi : ℚ) (b : ℕ)
    (tbl0 tbl1 : AnchorTable) (sides : SideTable) (sec : Fin 4)
    (ray : ℤ × ℚ × List ℤ) : Bool :=
  let (sign, cap, q) := ray
  let coeffs := filterPoly14 q
  let (B0, B1) := filter14AffineUpper D0 D1 a1 tLo tHi b tbl0 tbl1 sides sec coeffs
  let p : ℤ := cap.num
  let qd : ℤ := (cap.den : ℤ)
  let c0 : ℤ := shiftedFilter14Int coeffs sign p qd 0
  decide (0 < cap) &&
  decide (sign = 1 ∨ sign = -1) &&
  decide (q.length ≤ 6) &&
  decide (B0.num * qd ^ 14 < c0 * (B0.den : ℤ)) &&
  decide (B1.num * qd ^ 14 < c0 * (B1.den : ℤ)) &&
  (List.range 14).all (fun j => decide (0 ≤ shiftedFilter14Int coeffs sign p qd (j + 1)))

/-- Upper bound `max(M_hi(tLo), M_hi(tHi))` on sector `sec`'s 14th moment across `[tLo, tHi]`. -/
def sectorMass14 (D0 D1 a1 tLo tHi : ℚ) (b : ℕ)
    (tbl0 tbl1 : AnchorTable) (sides : SideTable) (sec : Fin 4) : ℚ :=
  let ((_, mh0), (_, mh1)) := sectorAffineBounds D0 D1 a1 tLo tHi b tbl0 tbl1 sides sec 14
  max mh0 mh1

/-! ## Section 2: Soundness of Affine Sandwich & One-Sided Affine Polynomial Filter -/

/-- Soundness of `affineEntryBounds`: for EVERY real `D = (1 - t)*D0 + t*D1` with `t ∈ [tLo, tHi] ⊆ [0, 1]`,
writing `s = (t - tLo) / (tHi - tLo) ∈ [0, 1]`,
`(1 - s) * L0 + s * L1 ≤ Z_spin1(D) ≤ (1 - s) * U0 + s * U1`. -/
theorem Z_spin1_affine_sandwich (n : ℕ) (hn : 4 ≤ n) (D0 D1 a0 a1 tLo tHi : ℚ)
    (hD01 : D0 < D1) (htLo0 : 0 ≤ tLo) (htLoHi : tLo < tHi) (htHi1 : tHi ≤ 1)
    (b : ℕ) (g : Fin 4) (e0 e1 : AnchorEntry) (side : Nat)
    (hZ0_lo : (e0.zLo : ℝ) ≤ Z_spin1 n (by omega) (D0 : ℝ) ((a0 + a1 * D0 : ℚ) : ℝ) (seamMat g) (b : ℝ))
    (hZ0_hi : Z_spin1 n (by omega) (D0 : ℝ) ((a0 + a1 * D0 : ℚ) : ℝ) (seamMat g) (b : ℝ) ≤ (e0.zHi : ℝ))
    (hV0_hi : Z_V_spin1 n (by omega) (D0 : ℝ) ((a0 + a1 * D0 : ℚ) : ℝ) (seamMat g) (b : ℝ) ≤ (e0.vHi : ℝ))
    (hZ1_lo : (e1.zLo : ℝ) ≤ Z_spin1 n (by omega) (D1 : ℝ) ((a0 + a1 * D1 : ℚ) : ℝ) (seamMat g) (b : ℝ))
    (hZ1_hi : Z_spin1 n (by omega) (D1 : ℝ) ((a0 + a1 * D1 : ℚ) : ℝ) (seamMat g) (b : ℝ) ≤ (e1.zHi : ℝ))
    (hV1_lo : (e1.vLo : ℝ) ≤ Z_V_spin1 n (by omega) (D1 : ℝ) ((a0 + a1 * D1 : ℚ) : ℝ) (seamMat g) (b : ℝ))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let t : ℝ := (1 - s) * (tLo : ℝ) + s * (tHi : ℝ)
    let D : ℝ := (1 - t) * (D0 : ℝ) + t * (D1 : ℝ)
    let ((l0, u0), (l1, u1)) := affineEntryBounds D0 D1 a1 tLo tHi b n e0 e1 side
    (1 - s) * (l0 : ℝ) + s * (l1 : ℝ) ≤
        Z_spin1 n (by omega) D ((a0 : ℝ) + (a1 : ℝ) * D) (seamMat g) (b : ℝ) ∧
      Z_spin1 n (by omega) D ((a0 : ℝ) + (a1 : ℝ) * D) (seamMat g) (b : ℝ) ≤
        (1 - s) * (u0 : ℝ) + s * (u1 : ℝ) := by
  intro t D
  have ht0 : 0 ≤ t := by
    have : (0 : ℝ) ≤ (tLo : ℝ) := by exact_mod_cast htLo0
    have : (tLo : ℝ) < (tHi : ℝ) := by exact_mod_cast htLoHi
    dsimp [t]; nlinarith
  have ht1 : t ≤ 1 := by
    have : (tHi : ℝ) ≤ 1 := by exact_mod_cast htHi1
    have : (tLo : ℝ) < (tHi : ℝ) := by exact_mod_cast htLoHi
    dsimp [t]; nlinarith
  have h1t : 0 ≤ 1 - t := by linarith
  have hD01R : (0 : ℝ) < (D1 : ℝ) - (D0 : ℝ) := by
    have : (D0 : ℝ) < (D1 : ℝ) := by exact_mod_cast hD01
    linarith
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hZ0_lo' : (e0.zLo : ℝ) ≤ Z_spin1 n (by omega) (D0 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D0 : ℝ)) (seamMat g) (b : ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_mul] using hZ0_lo
  have hZ0_hi' : Z_spin1 n (by omega) (D0 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D0 : ℝ)) (seamMat g) (b : ℝ) ≤ (e0.zHi : ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_mul] using hZ0_hi
  have hV0_hi' : Z_V_spin1 n (by omega) (D0 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D0 : ℝ)) (seamMat g) (b : ℝ) ≤ (e0.vHi : ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_mul] using hV0_hi
  have hZ1_lo' : (e1.zLo : ℝ) ≤ Z_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_mul] using hZ1_lo
  have hZ1_hi' : Z_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) ≤ (e1.zHi : ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_mul] using hZ1_hi
  have hV1_lo' : (e1.vLo : ℝ) ≤ Z_V_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_mul] using hV1_lo
  -- Upper chord bound
  have hU : Z_spin1 n (by omega) D ((a0 : ℝ) + (a1 : ℝ) * D) (seamMat g) (b : ℝ) ≤
      (1 - s) * (((1 - tLo) * e0.zHi + tLo * e1.zHi : ℚ) : ℝ) +
        s * (((1 - tHi) * e0.zHi + tHi * e1.zHi : ℚ) : ℝ) := by
    have hch := Z_spin1_chord_le n (by omega) (a0 : ℝ) (a1 : ℝ) (D0 : ℝ) (D1 : ℝ) t ht0 ht1 (seamMat g) (b : ℝ)
    have hcomb : (1 - t) * Z_spin1 n (by omega) (D0 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D0 : ℝ)) (seamMat g) (b : ℝ) +
        t * Z_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) ≤
        (1 - t) * (e0.zHi : ℝ) + t * (e1.zHi : ℝ) := by nlinarith
    have haff : (1 - t) * (e0.zHi : ℝ) + t * (e1.zHi : ℝ) =
        (1 - s) * (((1 - tLo) * e0.zHi + tLo * e1.zHi : ℚ) : ℝ) +
          s * (((1 - tHi) * e0.zHi + tHi * e1.zHi : ℚ) : ℝ) := by
      dsimp [t]; push_cast; ring
    linarith
  -- Lower bound by case split on `side`
  unfold affineEntryBounds
  dsimp only
  refine ⟨?_, hU⟩
  by_cases hs_zero : side = 0
  · simp only [hs_zero, ↓reduceIte]
    split_ifs with hc
    · have htan := Z_spin1_lower_tangent n (by omega) (a0 : ℝ) (a1 : ℝ) (D0 : ℝ) D (seamMat g) (b : ℝ)
      have hsub : D - (D0 : ℝ) = t * ((D1 : ℝ) - (D0 : ℝ)) := by dsimp [D]; ring
      rw [hsub] at htan
      have hc0R : 0 ≤ 1 - (tLo : ℝ) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ) := by
        exact_mod_cast hc.1
      have hc1R : 0 ≤ 1 - (tHi : ℝ) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ) := by
        exact_mod_cast hc.2
      have hct : 0 ≤ 1 - t * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ) := by
        have heq : 1 - t * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ) =
            (1 - s) * (1 - (tLo : ℝ) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)) +
            s * (1 - (tHi : ℝ) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)) := by
          dsimp [t]; ring
        rw [heq]; nlinarith
      have htb : 0 ≤ t * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) := by positivity
      have hlin : (1 - t * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)) * (e0.zLo : ℝ) -
          t * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (e0.vHi : ℝ) ≤
          Z_spin1 n (by omega) (D0 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D0 : ℝ)) (seamMat g) (b : ℝ) -
          (b : ℝ) * (t * ((D1 : ℝ) - (D0 : ℝ))) *
            (Z_V_spin1 n (by omega) (D0 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D0 : ℝ)) (seamMat g) (b : ℝ) +
              (a1 : ℝ) * (n : ℝ) * Z_spin1 n (by omega) (D0 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D0 : ℝ)) (seamMat g) (b : ℝ)) := by
        nlinarith
      have haff : (1 - s) * (((1 - tLo * ↑b * (D1 - D0) * a1 * ↑n) * e0.zLo - tLo * ↑b * (D1 - D0) * e0.vHi : ℚ) : ℝ) +
          s * (((1 - tHi * ↑b * (D1 - D0) * a1 * ↑n) * e0.zLo - tHi * ↑b * (D1 - D0) * e0.vHi : ℚ) : ℝ) =
          (1 - t * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)) * (e0.zLo : ℝ) -
          t * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (e0.vHi : ℝ) := by
        dsimp [t]; push_cast; ring
      linarith
    · have hpos := (Z_spin1_pos n (by omega) D ((a0 : ℝ) + (a1 : ℝ) * D) (seamMat g) (b : ℝ)).le
      push_cast; linarith
  · simp only [hs_zero, ↓reduceIte]
    by_cases hs_one : side = 1
    · simp only [hs_one, ↓reduceIte]
      have htan := Z_spin1_lower_tangent n (by omega) (a0 : ℝ) (a1 : ℝ) (D1 : ℝ) D (seamMat g) (b : ℝ)
      have hsub : D - (D1 : ℝ) = -(1 - t) * ((D1 : ℝ) - (D0 : ℝ)) := by dsimp [D]; ring
      rw [hsub] at htan
      have h1tb : 0 ≤ (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) := by positivity
      set c0R : ℝ := 1 + (1 - (tLo : ℝ)) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)
      set c1R : ℝ := 1 + (1 - (tHi : ℝ)) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)
      have hct_eq : 1 + (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ) =
          (1 - s) * c0R + s * c1R := by dsimp [t, c0R, c1R]; ring
      split_ifs with hcpos hcneg
      · have hc0 : 0 ≤ c0R := by dsimp only [c0R]; exact_mod_cast hcpos.1
        have hc1 : 0 ≤ c1R := by dsimp only [c1R]; exact_mod_cast hcpos.2
        have hct : 0 ≤ 1 + (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ) := by
          rw [hct_eq]; nlinarith only [hc0, hc1, hs0, hs1]
        have hm1 := mul_le_mul_of_nonneg_left hZ1_lo' hct
        have hm2 := mul_le_mul_of_nonneg_left hV1_lo' h1tb
        have hlin : (1 + (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)) * (e1.zLo : ℝ) +
            (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (e1.vLo : ℝ) ≤
            Z_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) -
            (b : ℝ) * (-(1 - t) * ((D1 : ℝ) - (D0 : ℝ))) *
              (Z_V_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) +
                (a1 : ℝ) * (n : ℝ) * Z_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ)) := by
          have hrhs : Z_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) -
              (b : ℝ) * (-(1 - t) * ((D1 : ℝ) - (D0 : ℝ))) *
                (Z_V_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) +
                  (a1 : ℝ) * (n : ℝ) * Z_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ)) =
              (1 + (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)) *
                Z_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) +
              (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) *
                Z_V_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) := by ring
          rw [hrhs]; linarith only [hm1, hm2]
        have haff : (1 - s) * (((1 + (1 - tLo) * ↑b * (D1 - D0) * a1 * ↑n) * e1.zLo + (1 - tLo) * ↑b * (D1 - D0) * e1.vLo : ℚ) : ℝ) +
            s * (((1 + (1 - tHi) * ↑b * (D1 - D0) * a1 * ↑n) * e1.zLo + (1 - tHi) * ↑b * (D1 - D0) * e1.vLo : ℚ) : ℝ) =
            (1 + (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)) * (e1.zLo : ℝ) +
            (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (e1.vLo : ℝ) := by
          dsimp [t]; push_cast; ring
        linarith only [htan, hlin, haff]
      · have hc0 : c0R ≤ 0 := by dsimp only [c0R]; exact_mod_cast hcneg.1
        have hc1 : c1R ≤ 0 := by dsimp only [c1R]; exact_mod_cast hcneg.2
        have hct : 1 + (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ) ≤ 0 := by
          rw [hct_eq]; nlinarith only [hc0, hc1, hs0, hs1]
        have hm1 := mul_le_mul_of_nonpos_left hZ1_hi' hct
        have hm2 := mul_le_mul_of_nonneg_left hV1_lo' h1tb
        have hlin : (1 + (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)) * (e1.zHi : ℝ) +
            (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (e1.vLo : ℝ) ≤
            Z_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) -
            (b : ℝ) * (-(1 - t) * ((D1 : ℝ) - (D0 : ℝ))) *
              (Z_V_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) +
                (a1 : ℝ) * (n : ℝ) * Z_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ)) := by
          have hrhs : Z_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) -
              (b : ℝ) * (-(1 - t) * ((D1 : ℝ) - (D0 : ℝ))) *
                (Z_V_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) +
                  (a1 : ℝ) * (n : ℝ) * Z_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ)) =
              (1 + (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)) *
                Z_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) +
              (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) *
                Z_V_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) := by ring
          rw [hrhs]; linarith only [hm1, hm2]
        have haff : (1 - s) * (((1 + (1 - tLo) * ↑b * (D1 - D0) * a1 * ↑n) * e1.zHi + (1 - tLo) * ↑b * (D1 - D0) * e1.vLo : ℚ) : ℝ) +
            s * (((1 + (1 - tHi) * ↑b * (D1 - D0) * a1 * ↑n) * e1.zHi + (1 - tHi) * ↑b * (D1 - D0) * e1.vLo : ℚ) : ℝ) =
            (1 + (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)) * (e1.zHi : ℝ) +
            (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (e1.vLo : ℝ) := by
          dsimp [t]; push_cast; ring
        linarith only [htan, hlin, haff]
      · set cminR : ℝ := min 0 (min c0R c1R)
        have hcmin_le_0 : cminR ≤ 0 := min_le_left _ _
        have hcmin_le_ct : cminR ≤ 1 + (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ) := by
          rw [hct_eq]
          have h0 : cminR ≤ c0R := le_trans (min_le_right _ _) (min_le_left _ _)
          have h1 : cminR ≤ c1R := le_trans (min_le_right _ _) (min_le_right _ _)
          nlinarith only [h0, h1, hs0, hs1]
        set Z1R := Z_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ)
        have hdz0 : 0 ≤ Z1R - (e1.zLo : ℝ) := by linarith only [hZ1_lo']
        have hdz1 : Z1R - (e1.zLo : ℝ) ≤ (e1.zHi : ℝ) - (e1.zLo : ℝ) := by linarith only [hZ1_hi']
        have hcross : cminR * ((e1.zHi : ℝ) - (e1.zLo : ℝ)) ≤
            (1 + (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)) * (Z1R - (e1.zLo : ℝ)) := by
          calc cminR * ((e1.zHi : ℝ) - (e1.zLo : ℝ))
              ≤ cminR * (Z1R - (e1.zLo : ℝ)) := mul_le_mul_of_nonpos_left hdz1 hcmin_le_0
            _ ≤ (1 + (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)) * (Z1R - (e1.zLo : ℝ)) :=
                mul_le_mul_of_nonneg_right hcmin_le_ct hdz0
        have hm2 := mul_le_mul_of_nonneg_left hV1_lo' h1tb
        have hlin : (1 + (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)) * (e1.zLo : ℝ) +
            cminR * ((e1.zHi : ℝ) - (e1.zLo : ℝ)) +
            (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (e1.vLo : ℝ) ≤
            Z1R - (b : ℝ) * (-(1 - t) * ((D1 : ℝ) - (D0 : ℝ))) *
              (Z_V_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) +
                (a1 : ℝ) * (n : ℝ) * Z1R) := by
          have hrhs : Z1R - (b : ℝ) * (-(1 - t) * ((D1 : ℝ) - (D0 : ℝ))) *
              (Z_V_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) +
                (a1 : ℝ) * (n : ℝ) * Z1R) =
              (1 + (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)) * (e1.zLo : ℝ) +
              (1 + (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)) * (Z1R - (e1.zLo : ℝ)) +
              (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) *
                Z_V_spin1 n (by omega) (D1 : ℝ) ((a0 : ℝ) + (a1 : ℝ) * (D1 : ℝ)) (seamMat g) (b : ℝ) := by ring
          rw [hrhs]; linarith only [hcross, hm2]
        have haff : (1 - s) * (((1 + (1 - tLo) * ↑b * (D1 - D0) * a1 * ↑n) * e1.zLo +
              min 0 (min (1 + (1 - tLo) * ↑b * (D1 - D0) * a1 * ↑n) (1 + (1 - tHi) * ↑b * (D1 - D0) * a1 * ↑n)) * (e1.zHi - e1.zLo) +
              (1 - tLo) * ↑b * (D1 - D0) * e1.vLo : ℚ) : ℝ) +
            s * (((1 + (1 - tHi) * ↑b * (D1 - D0) * a1 * ↑n) * e1.zLo +
              min 0 (min (1 + (1 - tLo) * ↑b * (D1 - D0) * a1 * ↑n) (1 + (1 - tHi) * ↑b * (D1 - D0) * a1 * ↑n)) * (e1.zHi - e1.zLo) +
              (1 - tHi) * ↑b * (D1 - D0) * e1.vLo : ℚ) : ℝ) =
            (1 + (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (a1 : ℝ) * (n : ℝ)) * (e1.zLo : ℝ) +
            cminR * ((e1.zHi : ℝ) - (e1.zLo : ℝ)) +
            (1 - t) * (b : ℝ) * ((D1 : ℝ) - (D0 : ℝ)) * (e1.vLo : ℝ) := by
          dsimp [t, cminR, c0R, c1R]; push_cast; ring
        linarith only [htan, hlin, haff]
    · simp only [hs_one, ↓reduceIte]
      have hpos := (Z_spin1_pos n (by omega) D ((a0 : ℝ) + (a1 : ℝ) * D) (seamMat g) (b : ℝ)).le
      push_cast; linarith

/-- Sector moment affine sandwich derived from the 4-seam affine enclosures at degree `d ∈ [4..14]`. -/
lemma sector_affine_sandwich (D0 D1 a1 tLo tHi : ℚ) (b d : ℕ) (hd4 : 4 ≤ d) (hd14 : d ≤ 14)
    (tbl0 tbl1 : AnchorTable) (sides : SideTable) (sec : Fin 4)
    (Zval : Fin 4 → ℝ) (Mval : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hZ : ∀ g : Fin 4,
      let ((l0, u0), (l1, u1)) := affineEntryBounds D0 D1 a1 tLo tHi b d
        (getEntry tbl0 d g) (getEntry tbl1 d g) (getSide sides d g)
      (1 - s) * (l0 : ℝ) + s * (l1 : ℝ) ≤ Zval g ∧ Zval g ≤ (1 - s) * (u0 : ℝ) + s * (u1 : ℝ))
    (hM_eq : Mval = ∑ g : Fin 4, (d4Weight sec g : ℝ) * Zval g) :
    let ((ml0, mh0), (ml1, mh1)) := sectorAffineBounds D0 D1 a1 tLo tHi b tbl0 tbl1 sides sec d
    (1 - s) * (ml0 : ℝ) + s * (ml1 : ℝ) ≤ Mval ∧ Mval ≤ (1 - s) * (mh0 : ℝ) + s * (mh1 : ℝ) := by
  unfold sectorAffineBounds
  have hnot : ¬ (d < 4 ∨ 14 < d) := by omega
  simp only [hnot, ↓reduceIte]
  have hsum4 : ∑ g : Fin 4, (d4Weight sec g : ℝ) * Zval g =
      (d4Weight sec 0 : ℝ) * Zval 0 + (d4Weight sec 1 : ℝ) * Zval 1 +
      (d4Weight sec 2 : ℝ) * Zval 2 + (d4Weight sec 3 : ℝ) * Zval 3 := by
    rw [Fin.sum_univ_four]
  rw [hM_eq, hsum4]
  have hstep : ∀ (g : Fin 4),
      let w := d4Weight sec g
      let ((l0, u0), (l1, u1)) := affineEntryBounds D0 D1 a1 tLo tHi b d
        (getEntry tbl0 d g) (getEntry tbl1 d g) (getSide sides d g)
      (1 - s) * ((if 0 ≤ w then w * l0 else w * u0 : ℚ) : ℝ) +
        s * ((if 0 ≤ w then w * l1 else w * u1 : ℚ) : ℝ) ≤ (w : ℝ) * Zval g ∧
      (w : ℝ) * Zval g ≤
        (1 - s) * ((if 0 ≤ w then w * u0 else w * l0 : ℚ) : ℝ) +
        s * ((if 0 ≤ w then w * u1 else w * l1 : ℚ) : ℝ) := fun g => by
    have hg := hZ g
    dsimp only at hg ⊢
    split_ifs with hw
    · have hwR : (0 : ℝ) ≤ (d4Weight sec g : ℝ) := by exact_mod_cast hw
      push_cast; constructor <;> nlinarith
    · have hwR : (d4Weight sec g : ℝ) ≤ 0 := by
        have : d4Weight sec g < 0 := not_le.mp hw
        exact_mod_cast this.le
      push_cast; constructor <;> nlinarith
  have h0 := hstep 0; have h1 := hstep 1; have h2 := hstep 2; have h3 := hstep 3
  dsimp only [List.foldl]
  by_cases hw0 : 0 ≤ d4Weight sec 0 <;>
  by_cases hw1 : 0 ≤ d4Weight sec 1 <;>
  by_cases hw2 : 0 ≤ d4Weight sec 2 <;>
  by_cases hw3 : 0 ≤ d4Weight sec 3 <;>
  · simp only [hw0, hw1, hw2, hw3, ↓reduceIte] at h0 h1 h2 h3 ⊢
    push_cast at h0 h1 h2 h3 ⊢
    exact ⟨by linarith only [h0.1, h1.1, h2.1, h3.1], by linarith only [h0.2, h1.2, h2.2, h3.2]⟩

set_option maxHeartbeats 600000 in
/-- One-sided affine degree-14 polynomial filter exclusion on `ι → ℝ` for EVERY `s ∈ [0, 1]`. -/
theorem polynomial_filter14_affine_tsum {ι : Type*} (lam : ι → ℝ)
    (D0 D1 a1 tLo tHi : ℚ) (b : ℕ)
    (tbl0 tbl1 : AnchorTable) (sides : SideTable) (sec : Fin 4)
    (ray : ℤ × ℚ × List ℤ) (hcheck : checkRay14Affine D0 D1 a1 tLo tHi b tbl0 tbl1 sides sec ray = true)
    (hsumm : ∀ n : ℕ, 4 ≤ n → Summable (fun i => |lam i| ^ n))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hmom : ∀ n : ℕ, 4 ≤ n → n ≤ 14 →
      let ((ml0, mh0), (ml1, mh1)) := sectorAffineBounds D0 D1 a1 tLo tHi b tbl0 tbl1 sides sec n
      (1 - s) * (ml0 : ℝ) + s * (ml1 : ℝ) ≤ (∑' i, lam i ^ n) ∧
        (∑' i, lam i ^ n) ≤ (1 - s) * (mh0 : ℝ) + s * (mh1 : ℝ)) :
    ∀ i : ι, (ray.1 : ℝ) * lam i < (ray.2.1 : ℝ) := by
  rcases ray with ⟨sign, cap, q⟩
  dsimp [checkRay14Affine] at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨hcap_pos, hsign_pm⟩, hq_len⟩, hB0_lt⟩, hB1_lt⟩, hall⟩
  set coeffs := filterPoly14 q
  set Bpair := filter14AffineUpper D0 D1 a1 tLo tHi b tbl0 tbl1 sides sec coeffs
  set B0 := Bpair.1
  set B1 := Bpair.2
  set Bs : ℝ := (1 - s) * (B0 : ℝ) + s * (B1 : ℝ)
  have hF_nn : ∀ x : ℝ, 0 ≤ ∑ d : Fin 15, (coeffs.getD d.val 0 : ℝ) * x ^ d.val := fun x => by
    rw [filterPoly14_eval_eq q hq_len x]; positivity
  -- Prove Bs < F(x) for all sign * x >= cap (by convexity of B0 < F and B1 < F!)
  have hB0_lt_c0 : (cap.den : ℝ) ^ 14 * (B0 : ℝ) <
      (shiftedFilter14Int coeffs sign cap.num (cap.den : ℤ) 0 : ℝ) := by
    have hden : (0 : ℝ) < (B0.den : ℝ) := Nat.cast_pos.mpr B0.pos
    have hR : (B0.num : ℝ) * (cap.den : ℝ) ^ 14 <
        (shiftedFilter14Int coeffs sign cap.num (cap.den : ℤ) 0 : ℝ) * (B0.den : ℝ) := by
      exact_mod_cast hB0_lt
    rw [Rat.cast_def]
    have : (cap.den : ℝ) ^ 14 * ((B0.num : ℝ) / (B0.den : ℝ)) =
        ((B0.num : ℝ) * (cap.den : ℝ) ^ 14) / (B0.den : ℝ) := by ring
    rw [this, div_lt_iff₀ hden]; exact hR
  have hB1_lt_c0 : (cap.den : ℝ) ^ 14 * (B1 : ℝ) <
      (shiftedFilter14Int coeffs sign cap.num (cap.den : ℤ) 0 : ℝ) := by
    have hden : (0 : ℝ) < (B1.den : ℝ) := Nat.cast_pos.mpr B1.pos
    have hR : (B1.num : ℝ) * (cap.den : ℝ) ^ 14 <
        (shiftedFilter14Int coeffs sign cap.num (cap.den : ℤ) 0 : ℝ) * (B1.den : ℝ) := by
      exact_mod_cast hB1_lt
    rw [Rat.cast_def]
    have : (cap.den : ℝ) ^ 14 * ((B1.num : ℝ) / (B1.den : ℝ)) =
        ((B1.num : ℝ) * (cap.den : ℝ) ^ 14) / (B1.den : ℝ) := by ring
    rw [this, div_lt_iff₀ hden]; exact hR
  have hBs_lt_c0 : (cap.den : ℝ) ^ 14 * Bs <
      (shiftedFilter14Int coeffs sign cap.num (cap.den : ℤ) 0 : ℝ) := by
    have h1s : 0 ≤ 1 - s := by linarith only [hs1]
    set c0R : ℝ := (shiftedFilter14Int coeffs sign cap.num (cap.den : ℤ) 0 : ℝ)
    have hmul : (1 - s) * ((cap.den : ℝ) ^ 14 * (B0 : ℝ)) + s * ((cap.den : ℝ) ^ 14 * (B1 : ℝ)) <
        (1 - s) * c0R + s * c0R := by
      by_cases hs_zero : s = 0
      · subst hs_zero; simpa using hB0_lt_c0
      · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
        have hL := mul_le_mul_of_nonneg_left hB0_lt_c0.le h1s
        have hR := mul_lt_mul_of_pos_left hB1_lt_c0 hs_pos
        linarith only [hL, hR]
    have hlhs : (cap.den : ℝ) ^ 14 * Bs =
        (1 - s) * ((cap.den : ℝ) ^ 14 * (B0 : ℝ)) + s * ((cap.den : ℝ) ^ 14 * (B1 : ℝ)) := by
      dsimp [Bs]; ring
    have hrhs : (1 - s) * c0R + s * c0R = c0R := by ring
    linarith only [hmul, hlhs, hrhs]
  have hF_gt : ∀ x : ℝ, (cap : ℝ) ≤ (sign : ℝ) * x →
      Bs < ∑ d : Fin 15, (coeffs.getD d.val 0 : ℝ) * x ^ d.val := fun x hx => by
    set y : ℝ := (sign : ℝ) * x - (cap : ℝ)
    have hy : 0 ≤ y := by dsimp [y]; linarith
    have hx_eq : x = (sign : ℝ) * ((cap : ℝ) + y) := by
      rcases hsign_pm with rfl | rfl <;> (dsimp [y]; push_cast; ring)
    have hq_pos : (0 : ℝ) < (cap.den : ℝ) := Nat.cast_pos.mpr cap.pos
    have hq14_pos : (0 : ℝ) < (cap.den : ℝ) ^ 14 := pow_pos hq_pos 14
    rw [hx_eq]
    suffices hmul : (cap.den : ℝ) ^ 14 * Bs <
        (cap.den : ℝ) ^ 14 * ∑ d : Fin 15, (coeffs.getD d.val 0 : ℝ) * ((sign : ℝ) * ((cap : ℝ) + y)) ^ d.val by
      exact lt_of_mul_lt_mul_left hmul hq14_pos.le
    rw [shiftedFilter14Int_eval_eq, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one]
    have htail_nn : 0 ≤ ∑ j : Fin 14,
        (shiftedFilter14Int coeffs sign cap.num (cap.den : ℤ) (j.val + 1) : ℝ) *
          ((cap.den : ℝ) * y) ^ (j.val + 1) := by
      refine Finset.sum_nonneg fun j _ => ?_
      have hj_ok : (0 : ℤ) ≤ shiftedFilter14Int coeffs sign cap.num (cap.den : ℤ) (j.val + 1) :=
        of_decide_eq_true (List.all_eq_true.mp hall j.val (List.mem_range.mpr j.isLt))
      exact mul_nonneg (by exact_mod_cast hj_ok) (pow_nonneg (mul_nonneg hq_pos.le hy) _)
    linarith
  -- Express `Bs` as sum over `d : Fin 15`
  have hfold_pair : ∀ (m : ℕ) (f0 f1 : ℕ → ℚ),
      (List.range m).foldl (fun (acc : ℚ × ℚ) d => (acc.1 + f0 d, acc.2 + f1 d)) (0, 0) =
        (∑ d ∈ Finset.range m, f0 d, ∑ d ∈ Finset.range m, f1 d) := by
    intro m f0 f1
    suffices ∀ init : ℚ × ℚ,
        (List.range m).foldl (fun acc d => (acc.1 + f0 d, acc.2 + f1 d)) init =
          (init.1 + ∑ d ∈ Finset.range m, f0 d, init.2 + ∑ d ∈ Finset.range m, f1 d) by
      simpa using this (0, 0)
    induction m with
    | zero => intro init; simp
    | succ k ih =>
      intro init
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ,
        Finset.sum_range_succ]
      ext <;> ring
  let term0 : ℕ → ℚ := fun d =>
    let c := coeffs.getD d 0
    if c = 0 then 0 else
      let ((ml0, mh0), _) := sectorAffineBounds D0 D1 a1 tLo tHi b tbl0 tbl1 sides sec d
      if 0 ≤ c then (c : ℚ) * mh0 else (c : ℚ) * ml0
  let term1 : ℕ → ℚ := fun d =>
    let c := coeffs.getD d 0
    if c = 0 then 0 else
      let (_, (ml1, mh1)) := sectorAffineBounds D0 D1 a1 tLo tHi b tbl0 tbl1 sides sec d
      if 0 ≤ c then (c : ℚ) * mh1 else (c : ℚ) * ml1
  have hBpair_eq : Bpair = (∑ d ∈ Finset.range 15, term0 d, ∑ d ∈ Finset.range 15, term1 d) := by
    dsimp [Bpair, filter14AffineUpper]
    have heq : (fun (acc : ℚ × ℚ) d =>
        let c : ℤ := coeffs.getD d 0
        if c = 0 then acc
        else
          let ((ml0, mh0), (ml1, mh1)) := sectorAffineBounds D0 D1 a1 tLo tHi b tbl0 tbl1 sides sec d
          if 0 ≤ c then (acc.1 + (c : ℚ) * mh0, acc.2 + (c : ℚ) * mh1)
          else (acc.1 + (c : ℚ) * ml0, acc.2 + (c : ℚ) * ml1)) =
        (fun acc d => (acc.1 + term0 d, acc.2 + term1 d)) := by
      funext acc d
      dsimp only [term0, term1]
      split_ifs <;> simp
    rw [heq, hfold_pair]
  have hBs_eq : Bs = ∑ d : Fin 15, ((1 - s) * (term0 d.val : ℝ) + s * (term1 d.val : ℝ)) := by
    dsimp [Bs, B0, B1]
    rw [hBpair_eq]
    simp only [Rat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact (Fin.sum_univ_eq_sum_range (fun d => (1 - s) * (term0 d : ℝ) + s * (term1 d : ℝ)) 15).symm
  have hterm_summ : ∀ d : Fin 15, Summable (fun i => (coeffs.getD d.val 0 : ℝ) * lam i ^ d.val) := fun d => by
    by_cases h0 : (coeffs.getD d.val 0 : ℝ) = 0
    · simp_rw [h0, zero_mul]; exact summable_zero
    · have hd4 : 4 ≤ d.val := by
        by_contra hlt; push Not at hlt; apply h0
        dsimp only [coeffs]; rw [filterPoly14_zero_low q d hlt]; norm_num
      have habs : Summable (fun i => |lam i ^ d.val|) := by
        have h := hsumm d.val hd4
        have heq : (fun i => |lam i ^ d.val|) = (fun i => |lam i| ^ d.val) := funext fun i => abs_pow (lam i) d.val
        rw [heq]; exact h
      exact (Summable.of_abs habs).mul_left _
  have hF_summ : Summable (fun i => ∑ d : Fin 15, (coeffs.getD d.val 0 : ℝ) * lam i ^ d.val) :=
    summable_sum fun d _ => hterm_summ d
  have htsum_le : ∑' i, (∑ d : Fin 15, (coeffs.getD d.val 0 : ℝ) * lam i ^ d.val) ≤ Bs := by
    rw [hBs_eq, Summable.tsum_finsetSum fun d _ => hterm_summ d]
    simp_rw [tsum_mul_left]
    refine Finset.sum_le_sum fun d _ => ?_
    by_cases h0 : coeffs.getD d.val 0 = 0
    · dsimp only [term0, term1]; rw [h0]; simp
    · have hd4 : 4 ≤ d.val := by
        by_contra hlt; push Not at hlt; apply h0
        dsimp only [coeffs]; exact filterPoly14_zero_low q d hlt
      have hm := hmom d.val hd4 (by omega)
      set p := sectorAffineBounds D0 D1 a1 tLo tHi b tbl0 tbl1 sides sec d.val
      have hm1 : (1 - s) * (p.1.1 : ℝ) + s * (p.2.1 : ℝ) ≤ ∑' i, lam i ^ d.val := hm.1
      have hm2 : ∑' i, lam i ^ d.val ≤ (1 - s) * (p.1.2 : ℝ) + s * (p.2.2 : ℝ) := hm.2
      dsimp only [term0, term1]
      simp only [h0, ↓reduceIte]
      split_ifs with hcpos
      · have hcR : (0 : ℝ) ≤ (coeffs.getD d.val 0 : ℝ) := by exact_mod_cast hcpos
        change (coeffs.getD d.val 0 : ℝ) * ∑' i, lam i ^ d.val ≤
          (1 - s) * (((coeffs.getD d.val 0 : ℚ) * p.1.2 : ℚ) : ℝ) +
          s * (((coeffs.getD d.val 0 : ℚ) * p.2.2 : ℚ) : ℝ)
        push_cast; nlinarith only [hm2, hcR]
      · have hcR : (coeffs.getD d.val 0 : ℝ) ≤ 0 := by
          have : coeffs.getD d.val 0 < 0 := not_le.mp hcpos
          exact_mod_cast this.le
        change (coeffs.getD d.val 0 : ℝ) * ∑' i, lam i ^ d.val ≤
          (1 - s) * (((coeffs.getD d.val 0 : ℚ) * p.1.1 : ℚ) : ℝ) +
          s * (((coeffs.getD d.val 0 : ℚ) * p.2.1 : ℚ) : ℝ)
        push_cast; nlinarith only [hm1, hcR]
  intro i
  by_contra hge; push Not at hge
  have hsingle : (∑ d : Fin 15, (coeffs.getD d.val 0 : ℝ) * lam i ^ d.val) ≤
      ∑' k, (∑ d : Fin 15, (coeffs.getD d.val 0 : ℝ) * lam k ^ d.val) :=
    hF_summ.le_tsum i (fun k _ => hF_nn (lam k))
  have hgt := hF_gt (lam i) hge
  linarith

/-! ## Section 3: Temperature Transfer `(14 → 22)` & Pure-Kernel `SubChordCert` -/

/-- Finite `ℓ^r` monotonicity (`r ≥ 1`): `∑_{k ∈ s} u_k^r ≤ (∑_{k ∈ s} u_k)^r` for `u_k ≥ 0`. -/
private lemma finset_rpow_sum_le' {ι : Type*} (s : Finset ι) (u : ι → ℝ)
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

/-- **Temperature-Transfer Temporal Purity Bound (`14 → 22` at `L = 112`)**:
uses the clean reduced exponent `(U - 1)^11 ≤ R^7` (`22 / 14 = 11 / 7`)! -/
theorem temp_transfer_14_22 {d : ℕ} (E : Fin d → ℝ) (k₀ : Fin d)
    (_hmin : ∀ k : Fin d, E k₀ ≤ E k) (hE0_le : E k₀ ≤ 0)
    {U R : ℝ} (hU1 : 1 < U) (hR0 : 0 ≤ R)
    (hZ14_le : ∑ k : Fin d, Real.exp (-(14 : ℝ) * E k) ≤ U)
    (hpow : (U - 1) ^ 11 ≤ R ^ 7) :
    (1 + R)⁻¹ ^ 2 ≤
      (∑ k : Fin d, Real.exp (-44 * E k)) / (∑ k : Fin d, Real.exp (-22 * E k)) ^ 2 := by
  let s' : Finset (Fin d) := Finset.univ.erase k₀
  have hw0_ge1 : (1 : ℝ) ≤ Real.exp (-(14 : ℝ) * E k₀) := Real.one_le_exp (by nlinarith)
  let u : Fin d → ℝ := fun k => Real.exp (-(14 : ℝ) * (E k - E k₀))
  have hu_nn : ∀ k ∈ s', 0 ≤ u k := fun k _ => (Real.exp_pos _).le
  have hsum_u_le : ∑ k ∈ s', u k ≤ U - 1 := by
    have hsplit : ∑ k : Fin d, Real.exp (-(14 : ℝ) * E k) =
        Real.exp (-(14 : ℝ) * E k₀) * (1 + ∑ k ∈ s', u k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), mul_add, mul_one, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [u]; rw [← Real.exp_add]; congr 1; ring
    rw [hsplit] at hZ14_le
    have hnn : 0 ≤ ∑ k ∈ s', u k := Finset.sum_nonneg hu_nn
    have h1 : 1 + ∑ k ∈ s', u k ≤ U := by nlinarith
    linarith
  have hr : (1 : ℝ) ≤ 11 / 7 := by norm_num
  have hsum_ur : ∑ k ∈ s', u k ^ (11 / 7 : ℝ) ≤ R := by
    have h1 := finset_rpow_sum_le' s' u hu_nn hr
    have h2 : (∑ k ∈ s', u k) ^ (11 / 7 : ℝ) ≤ (U - 1) ^ (11 / 7 : ℝ) :=
      Real.rpow_le_rpow (Finset.sum_nonneg hu_nn) hsum_u_le (by positivity)
    have h3 : (U - 1) ^ (11 / 7 : ℝ) ≤ R := by
      have hU_pos : 0 < U - 1 := by linarith
      have hpow7 : ((U - 1) ^ (11 / 7 : ℝ)) ^ (7 : ℕ) ≤ R ^ (7 : ℕ) := by
        rw [← Real.rpow_natCast ((U - 1) ^ (11 / 7 : ℝ)) 7, ← Real.rpow_mul hU_pos.le]
        have h11 : (11 / 7 : ℝ) * (7 : ℕ) = (11 : ℕ) := by norm_num
        rw [h11, Real.rpow_natCast]; exact hpow
      by_contra hgt; push Not at hgt
      have hlt := pow_lt_pow_left₀ hgt hR0 (by norm_num : 7 ≠ 0)
      linarith
    exact h1.trans (h2.trans h3)
  have hZ22_eq : ∑ k : Fin d, Real.exp (-22 * E k) =
      Real.exp (-22 * E k₀) * (1 + ∑ k ∈ s', u k ^ (11 / 7 : ℝ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), mul_add, mul_one, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [u]; rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  have hZ22_pos : 0 < ∑ k : Fin d, Real.exp (-22 * E k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨k₀, Finset.mem_univ k₀⟩
  have hZ44_ge : (Real.exp (-22 * E k₀)) ^ 2 ≤ ∑ k : Fin d, Real.exp (-44 * E k) := by
    have hsq : (Real.exp (-22 * E k₀)) ^ 2 = Real.exp (-44 * E k₀) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq]
    exact Finset.single_le_sum (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ k₀)
  have hZ22_le : ∑ k : Fin d, Real.exp (-22 * E k) ≤ Real.exp (-22 * E k₀) * (1 + R) := by
    rw [hZ22_eq]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have h1 : (Real.exp (-22 * E k₀)) ^ 2 / (Real.exp (-22 * E k₀) * (1 + R)) ^ 2 ≤
      (∑ k : Fin d, Real.exp (-44 * E k)) / (∑ k : Fin d, Real.exp (-22 * E k)) ^ 2 := by
    calc (Real.exp (-22 * E k₀)) ^ 2 / (Real.exp (-22 * E k₀) * (1 + R)) ^ 2
        ≤ (Real.exp (-22 * E k₀)) ^ 2 / (∑ k : Fin d, Real.exp (-22 * E k)) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hZ22_pos 2)
            (pow_le_pow_left₀ hZ22_pos.le hZ22_le 2)
      _ ≤ (∑ k : Fin d, Real.exp (-44 * E k)) / (∑ k : Fin d, Real.exp (-22 * E k)) ^ 2 :=
          div_le_div_of_nonneg_right hZ44_ge (sq_nonneg _)
  have hcancel : (Real.exp (-22 * E k₀)) ^ 2 / (Real.exp (-22 * E k₀) * (1 + R)) ^ 2 = (1 + R)⁻¹ ^ 2 := by
    have he : Real.exp (-22 * E k₀) ≠ 0 := (Real.exp_pos _).ne'
    have hr1 : (1 + R) ≠ 0 := by linarith
    rw [mul_pow, inv_pow, ← one_div]
    field_simp [he, hr1]
  rwa [hcancel] at h1

/-- Complete certificate for ONE affine sub-chord `[tLo, tHi] ⊆ [0, 1]` on `[D0, D1]` at `b = (14, 22)`.
Runs 4 upward-rounded bootstrap rounds `(56, 22) → (896, 352)` to reach `< 1/100`! -/
structure SubChordCert where
  D0 : ℚ
  D1 : ℚ
  a0 : ℚ
  a1 : ℚ
  tLo : ℚ
  tHi : ℚ
  sides14 : SideTable
  sides22 : SideTable
  rays14 : List (ℤ × ℚ × List ℤ)   -- 8 rays: (A1+, A1-, B+, B-, A2+, A2-, E+, E-)
  rays22 : List (ℤ × ℚ × List ℤ)
  lo14 : ℚ
  lo14_14_lo : ℚ
  lo14_14_hi : ℚ
  cap14_14_0 : ℚ
  cap14_14_1 : ℚ
  cap14_14_2 : ℚ
  cap14_14_3 : ℚ
  u112_ceil : ℚ
  relTail : ℚ
  lo22 : ℚ
  lo22_14_lo : ℚ
  lo22_14_hi : ℚ
  cap22_14_0 : ℚ
  cap22_14_1 : ℚ
  cap22_14_2 : ℚ
  cap22_14_3 : ℚ
  p0 : ℚ
  q0 : ℚ
  p1 : ℚ
  q1 : ℚ
  p2 : ℚ
  q2 : ℚ
  p3 : ℚ
  q3 : ℚ
  p4 : ℚ
  q4 : ℚ

/-- Helper sub-checkers for `checkSubChordD4` (keeps unpacking flat & fast). -/
def checkSubDomain (c : SubChordCert) : Bool :=
  decide (c.D0 < c.D1) && decide (0 ≤ c.tLo) && decide (c.tLo < c.tHi) && decide (c.tHi ≤ 1)

def checkSubRays (D0 D1 a1 tLo tHi : ℚ) (b : ℕ) (tbl0 tbl1 : AnchorTable) (sides : SideTable)
    (rays : List (ℤ × ℚ × List ℤ)) : Bool :=
  let r := fun i => rays.getD i (1, 1, [])
  decide ((r 0).1 = 1) && decide ((r 1).1 = -1) &&
  decide ((r 2).1 = 1) && decide ((r 3).1 = -1) &&
  decide ((r 4).1 = 1) && decide ((r 5).1 = -1) &&
  decide ((r 6).1 = 1) && decide ((r 7).1 = -1) &&
  checkRay14Affine D0 D1 a1 tLo tHi b tbl0 tbl1 sides 0 (r 0) &&
  checkRay14Affine D0 D1 a1 tLo tHi b tbl0 tbl1 sides 0 (r 1) &&
  checkRay14Affine D0 D1 a1 tLo tHi b tbl0 tbl1 sides 1 (r 2) &&
  checkRay14Affine D0 D1 a1 tLo tHi b tbl0 tbl1 sides 1 (r 3) &&
  checkRay14Affine D0 D1 a1 tLo tHi b tbl0 tbl1 sides 2 (r 4) &&
  checkRay14Affine D0 D1 a1 tLo tHi b tbl0 tbl1 sides 2 (r 5) &&
  checkRay14Affine D0 D1 a1 tLo tHi b tbl0 tbl1 sides 3 (r 6) &&
  checkRay14Affine D0 D1 a1 tLo tHi b tbl0 tbl1 sides 3 (r 7)

def checkSubPows (rays : List (ℤ × ℚ × List ℤ)) (lo lo14_lo lo14_hi c0 c1 c2 c3 : ℚ) : Bool :=
  let r := fun i => rays.getD i (1, 1, [])
  decide (0 < lo) && decide (0 < lo14_lo) && decide (0 < lo14_hi) &&
  decide (lo14_lo ≤ lo ^ 14) && decide (lo ^ 14 ≤ lo14_hi) &&
  decide (0 < c1) && decide (0 < c2) && decide (0 < c3) &&
  decide ((max (r 0).2.1 (r 1).2.1) ^ 14 ≤ c0) &&
  decide ((max (r 2).2.1 (r 3).2.1) ^ 14 ≤ c1) &&
  decide ((max (r 4).2.1 (r 5).2.1) ^ 14 ≤ c2) &&
  decide ((max (r 6).2.1 (r 7).2.1) ^ 14 ≤ c3)

def checkSubDomInit (tbl0_14 tbl1_14 tbl0_22 tbl1_22 : AnchorTable) (c : SubChordCert) : Bool :=
  let m14_0 := sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 14 tbl0_14 tbl1_14 c.sides14 0
  let m14_1 := sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 14 tbl0_14 tbl1_14 c.sides14 1
  let m14_2 := sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 14 tbl0_14 tbl1_14 c.sides14 2
  let m14_3 := sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 14 tbl0_14 tbl1_14 c.sides14 3
  let o14_8 := 2 * cappedMassQ m14_1 c.cap14_14_1 8 +
               cappedMassQ m14_2 c.cap14_14_2 8 +
               2 * cappedMassQ m14_3 c.cap14_14_3 8
  let tail14_112 := (m14_0 - c.lo14_14_lo) ^ 8 + o14_8
  let m22_0 := sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 22 tbl0_22 tbl1_22 c.sides22 0
  let m22_1 := sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 22 tbl0_22 tbl1_22 c.sides22 1
  let m22_2 := sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 22 tbl0_22 tbl1_22 c.sides22 2
  let m22_3 := sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 22 tbl0_22 tbl1_22 c.sides22 3
  let o22_4 := 2 * cappedMassQ m22_1 c.cap22_14_1 4 +
               cappedMassQ m22_2 c.cap22_14_2 4 +
               2 * cappedMassQ m22_3 c.cap22_14_3 4
  let o22_8 := 2 * cappedMassQ m22_1 c.cap22_14_1 8 +
               cappedMassQ m22_2 c.cap22_14_2 8 +
               2 * cappedMassQ m22_3 c.cap22_14_3 8
  let tail22_56 := (m22_0 - c.lo22_14_lo) ^ 4 + o22_4
  decide (cappedMassQ m14_0 c.lo14_14_hi 8 + o14_8 < 1) &&
  decide (c.lo14_14_lo ≤ m14_0) &&
  decide (cappedMassQ m22_0 c.lo22_14_hi 8 + o22_8 < 1) &&
  decide (c.lo22_14_lo ≤ m22_0) &&
  decide (c.cap14_14_0 ^ 8 + tail14_112 ≤ c.u112_ceil) &&
  decide ((1 : ℚ) < c.u112_ceil) &&
  decide (0 ≤ c.relTail) &&
  decide ((c.u112_ceil - 1) ^ 11 ≤ c.relTail ^ 7) &&
  decide (1 - (1 + tail22_56 / c.lo22_14_lo ^ 4)⁻¹ ^ 2 ≤ c.p0) &&
  decide (1 - (1 + c.relTail)⁻¹ ^ 2 ≤ c.q0) &&
  decide (0 ≤ tail22_56) &&
  decide (0 ≤ m14_1) && decide (0 ≤ m14_2) && decide (0 ≤ m14_3) &&
  decide (0 ≤ m22_1) && decide (0 ≤ m22_2) && decide (0 ≤ m22_3)

def checkSubBoot4 (c : SubChordCert) : Bool :=
  decide (0 ≤ c.p0) && decide (c.p0 < 1) && decide (0 ≤ c.q0) && decide (c.q0 < 1) &&
  decide (0 ≤ c.p1) && decide (c.p1 < 1) && decide (0 ≤ c.q1) && decide (c.q1 < 1) &&
  decide (0 ≤ c.p2) && decide (c.p2 < 1) && decide (0 ≤ c.q2) && decide (c.q2 < 1) &&
  decide (0 ≤ c.p3) && decide (c.p3 < 1) && decide (0 ≤ c.q3) && decide (c.q3 < 1) &&
  decide (c.p4 < 1 / 100) && decide (c.q4 < 1 / 100) &&
  decide (fQ (1 - (1 - c.p0) ^ 2 * (1 - c.q0)) ≤ c.p1) &&
  decide (fQ (1 - (1 - c.q0) ^ 2 * (1 - c.p1)) ≤ c.q1) &&
  decide (fQ (1 - (1 - c.p1) ^ 2 * (1 - c.q1)) ≤ c.p2) &&
  decide (fQ (1 - (1 - c.q1) ^ 2 * (1 - c.p2)) ≤ c.q2) &&
  decide (fQ (1 - (1 - c.p2) ^ 2 * (1 - c.q2)) ≤ c.p3) &&
  decide (fQ (1 - (1 - c.q2) ^ 2 * (1 - c.p3)) ≤ c.q3) &&
  decide (fQ (1 - (1 - c.p3) ^ 2 * (1 - c.q3)) ≤ c.p4) &&
  decide (fQ (1 - (1 - c.q3) ^ 2 * (1 - c.p4)) ≤ c.q4)

def checkSubBoot5 (c : SubChordCert) (p5 q5 : ℚ) : Bool :=
  decide (0 ≤ c.p0) && decide (c.p0 < 1) && decide (0 ≤ c.q0) && decide (c.q0 < 1) &&
  decide (0 ≤ c.p1) && decide (c.p1 < 1) && decide (0 ≤ c.q1) && decide (c.q1 < 1) &&
  decide (0 ≤ c.p2) && decide (c.p2 < 1) && decide (0 ≤ c.q2) && decide (c.q2 < 1) &&
  decide (0 ≤ c.p3) && decide (c.p3 < 1) && decide (0 ≤ c.q3) && decide (c.q3 < 1) &&
  decide (0 ≤ c.p4) && decide (c.p4 < 1) && decide (0 ≤ c.q4) && decide (c.q4 < 1) &&
  decide (p5 < 1 / 100) && decide (q5 < 1 / 100) &&
  decide (fQ (1 - (1 - c.p0) ^ 2 * (1 - c.q0)) ≤ c.p1) &&
  decide (fQ (1 - (1 - c.q0) ^ 2 * (1 - c.p1)) ≤ c.q1) &&
  decide (fQ (1 - (1 - c.p1) ^ 2 * (1 - c.q1)) ≤ c.p2) &&
  decide (fQ (1 - (1 - c.q1) ^ 2 * (1 - c.p2)) ≤ c.q2) &&
  decide (fQ (1 - (1 - c.p2) ^ 2 * (1 - c.q2)) ≤ c.p3) &&
  decide (fQ (1 - (1 - c.q2) ^ 2 * (1 - c.p3)) ≤ c.q3) &&
  decide (fQ (1 - (1 - c.p3) ^ 2 * (1 - c.q3)) ≤ c.p4) &&
  decide (fQ (1 - (1 - c.q3) ^ 2 * (1 - c.p4)) ≤ c.q4) &&
  decide (fQ (1 - (1 - c.p4) ^ 2 * (1 - c.q4)) ≤ p5) &&
  decide (fQ (1 - (1 - c.q4) ^ 2 * (1 - p5)) ≤ q5)

/-- Shared pre-bootstrap verifier (domain + rays + 14th powers + dominance/initialization). -/
def checkSubChordInitD4 (tbl0_14 tbl1_14 tbl0_22 tbl1_22 : AnchorTable) (c : SubChordCert) : Bool :=
  checkSubDomain c &&
  checkSubRays c.D0 c.D1 c.a1 c.tLo c.tHi 14 tbl0_14 tbl1_14 c.sides14 c.rays14 &&
  checkSubRays c.D0 c.D1 c.a1 c.tLo c.tHi 22 tbl0_22 tbl1_22 c.sides22 c.rays22 &&
  checkSubPows c.rays14 c.lo14 c.lo14_14_lo c.lo14_14_hi c.cap14_14_0 c.cap14_14_1 c.cap14_14_2 c.cap14_14_3 &&
  checkSubPows c.rays22 c.lo22 c.lo22_14_lo c.lo22_14_hi c.cap22_14_0 c.cap22_14_1 c.cap22_14_2 c.cap22_14_3 &&
  checkSubDomInit tbl0_14 tbl1_14 tbl0_22 tbl1_22 c

/-- Single pure-kernel Boolean verifier for `SubChordCert` (4 bootstrap rounds, `L ≥ 896`). -/
def checkSubChordD4 (tbl0_14 tbl1_14 tbl0_22 tbl1_22 : AnchorTable) (c : SubChordCert) : Bool :=
  checkSubChordInitD4 tbl0_14 tbl1_14 tbl0_22 tbl1_22 c &&
  checkSubBoot4 c

/-- Single pure-kernel Boolean verifier for 5-round `SubChordCert` (`L ≥ 1792`, `γ > log 20 / 704`). -/
def checkSubChordD4_5 (tbl0_14 tbl1_14 tbl0_22 tbl1_22 : AnchorTable) (c : SubChordCert) (p5 q5 : ℚ) : Bool :=
  checkSubChordInitD4 tbl0_14 tbl1_14 tbl0_22 tbl1_22 c &&
  checkSubBoot5 c p5 q5

/-! ## Section 4: Master Continuous Sub-Chord Physical Spin-1 Haldane Gap Theorem -/

/-- Helper: combine `+` and `-` affine rays into `|lam i| < max cap_+ cap_-`. -/
private lemma affine_sector_abs_lt {ι : Type*} (lam : ι → ℝ)
    (D0 D1 a1 tLo tHi : ℚ) (b : ℕ) (tbl0 tbl1 : AnchorTable) (sides : SideTable) (sec : Fin 4)
    (rayP rayN : ℤ × ℚ × List ℤ)
    (hsignP : rayP.1 = 1) (hsignN : rayN.1 = -1)
    (hchkP : checkRay14Affine D0 D1 a1 tLo tHi b tbl0 tbl1 sides sec rayP = true)
    (hchkN : checkRay14Affine D0 D1 a1 tLo tHi b tbl0 tbl1 sides sec rayN = true)
    (hsumm : ∀ n : ℕ, 4 ≤ n → Summable (fun i => |lam i| ^ n))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hmom : ∀ n : ℕ, 4 ≤ n → n ≤ 14 →
      let ((ml0, mh0), (ml1, mh1)) := sectorAffineBounds D0 D1 a1 tLo tHi b tbl0 tbl1 sides sec n
      (1 - s) * (ml0 : ℝ) + s * (ml1 : ℝ) ≤ (∑' i, lam i ^ n) ∧
        (∑' i, lam i ^ n) ≤ (1 - s) * (mh0 : ℝ) + s * (mh1 : ℝ)) :
    ∀ i : ι, |lam i| < ((max rayP.2.1 rayN.2.1 : ℚ) : ℝ) := by
  intro i
  have hP := polynomial_filter14_affine_tsum lam D0 D1 a1 tLo tHi b tbl0 tbl1 sides sec rayP hchkP hsumm hs0 hs1 hmom i
  have hN := polynomial_filter14_affine_tsum lam D0 D1 a1 tLo tHi b tbl0 tbl1 sides sec rayN hchkN hsumm hs0 hs1 hmom i
  rw [hsignP] at hP; rw [hsignN] at hN
  push_cast at hP hN ⊢
  rw [abs_lt]
  exact ⟨by linarith [le_max_right (rayP.2.1 : ℝ) (rayN.2.1 : ℝ)],
         by linarith [le_max_left (rayP.2.1 : ℝ) (rayN.2.1 : ℝ)]⟩

/-- Helper: dominant eigenvalue extraction & tail bound from 4-sector upper masses `m0, m1, m2, m3`. -/
private lemma extract_dominant_and_tail_gen
    {ι : Fin 4 → Type*} (lam : ∀ s : Fin 4, ι s → ℝ)
    (Z : ℕ → ℝ) (m0 m1 m2 m3 lo lo14_lo lo14_hi c14_1 c14_2 c14_3 : ℚ)
    (hsumm : ∀ s : Fin 4, ∀ n : ℕ, 4 ≤ n → Summable (fun i => |lam s i| ^ n))
    (hZ_even : ∀ n : ℕ, Even n → 4 ≤ n →
      Z n = (∑' i, lam 0 i ^ n) + 2 * (∑' i, lam 1 i ^ n) +
            (∑' i, lam 2 i ^ n) + 2 * (∑' i, lam 3 i ^ n))
    (hm0_ub : ∑' i, lam 0 i ^ 14 ≤ (m0 : ℝ))
    (hm1_ub : ∑' i, lam 1 i ^ 14 ≤ (m1 : ℝ))
    (hm2_ub : ∑' i, lam 2 i ^ 14 ≤ (m2 : ℝ))
    (hm3_ub : ∑' i, lam 3 i ^ 14 ≤ (m3 : ℝ))
    (hcap1 : ∀ i, |lam 1 i| ^ 14 ≤ (c14_1 : ℝ))
    (hcap2 : ∀ i, |lam 2 i| ^ 14 ≤ (c14_2 : ℝ))
    (hcap3 : ∀ i, |lam 3 i| ^ 14 ≤ (c14_3 : ℝ))
    (hc1_pos : (0 : ℚ) < c14_1) (hc2_pos : (0 : ℚ) < c14_2) (hc3_pos : (0 : ℚ) < c14_3)
    (hlo_pos : (0 : ℚ) < lo) (hlo_hi_pos : (0 : ℚ) < lo14_hi)
    (hlo_lo_le : lo14_lo ≤ lo ^ 14) (hlo_le_hi : lo ^ 14 ≤ lo14_hi)
    (hm0_ge : lo14_lo ≤ m0)
    (hm1_nn : 0 ≤ m1) (hm2_nn : 0 ≤ m2) (hm3_nn : 0 ≤ m3)
    (hdom_lt1 : cappedMassQ m0 lo14_hi 8 +
      (2 * cappedMassQ m1 c14_1 8 + cappedMassQ m2 c14_2 8 + 2 * cappedMassQ m3 c14_3 8) < 1)
    (hZ112_ge1 : 1 ≤ Z 112) :
    ∃ i₀ : ι 0, (lo : ℝ) < |lam 0 i₀| ∧
      (∀ r : ℕ, 1 ≤ r →
        Z (14 * r) - |lam 0 i₀| ^ (14 * r) ≤
          ((m0 - lo14_lo) ^ r +
            (2 * cappedMassQ m1 c14_1 r + cappedMassQ m2 c14_2 r + 2 * cappedMassQ m3 c14_3 r) : ℚ)) := by
  have hpow14 : ∀ x : ℝ, x ^ 14 = |x| ^ 14 := fun x => by
    rw [show (14 : ℕ) = 2 * 7 by rfl, pow_mul, pow_mul, sq_abs]
  have hm0' : ∑' i, |lam 0 i| ^ 14 ≤ (m0 : ℝ) := by simpa [hpow14] using hm0_ub
  have hm1' : ∑' i, |lam 1 i| ^ 14 ≤ (m1 : ℝ) := by simpa [hpow14] using hm1_ub
  have hm2' : ∑' i, |lam 2 i| ^ 14 ≤ (m2 : ℝ) := by simpa [hpow14] using hm2_ub
  have hm3' : ∑' i, |lam 3 i| ^ 14 ≤ (m3 : ℝ) := by simpa [hpow14] using hm3_ub
  have hother : ∀ r : ℕ, 1 ≤ r →
      2 * (∑' i, lam 1 i ^ (14 * r)) + (∑' i, lam 2 i ^ (14 * r)) + 2 * (∑' i, lam 3 i ^ (14 * r)) ≤
      ((2 * cappedMassQ m1 c14_1 r + cappedMassQ m2 c14_2 r + 2 * cappedMassQ m3 c14_3 r : ℚ) : ℝ) := fun r hr => by
    have hbnd : ∀ (s : Fin 4) (ms c14 : ℚ), (0 : ℚ) < c14 → 0 ≤ ms →
        (∑' i, |lam s i| ^ 14 ≤ (ms : ℝ)) → (∀ i, |lam s i| ^ 14 ≤ (c14 : ℝ)) →
        ∑' i, lam s i ^ (14 * r) ≤ (cappedMassQ ms c14 r : ℝ) := fun s ms c14 hc hm hmb hcap => by
      have hcm := capped_mass_tsum (fun i => |lam s i| ^ 14)
        (by exact_mod_cast hc) (by exact_mod_cast hm)
        (fun i => pow_nonneg (abs_nonneg _) 14) hcap (hsumm s 14 (by omega)) hmb hr
      have hrew : ∀ i, lam s i ^ (14 * r) = (|lam s i| ^ 14) ^ r := fun i => by rw [pow_mul, hpow14]
      simp_rw [hrew]; rw [cappedMassQ_cast]; exact hcm.2
    have h1 := hbnd 1 m1 c14_1 hc1_pos hm1_nn hm1' hcap1
    have h2 := hbnd 2 m2 c14_2 hc2_pos hm2_nn hm2' hcap2
    have h3 := hbnd 3 m3 c14_3 hc3_pos hm3_nn hm3' hcap3
    push_cast; linarith
  have hex_dom : ∃ i₀ : ι 0, (lo : ℝ) < |lam 0 i₀| := by
    by_contra hno; push Not at hno
    have hcap0 : ∀ i, |lam 0 i| ^ 14 ≤ (lo14_hi : ℝ) := fun i =>
      (pow_le_pow_left₀ (abs_nonneg _) (hno i) 14).trans (by exact_mod_cast hlo_le_hi)
    have hm0_nn : (0 : ℚ) ≤ m0 := by
      have hR : (0 : ℝ) ≤ (m0 : ℝ) := le_trans (tsum_nonneg fun i => pow_nonneg (abs_nonneg _) 14) hm0'
      exact_mod_cast hR
    have hcm0 := capped_mass_tsum (fun i => |lam 0 i| ^ 14)
      (by exact_mod_cast hlo_hi_pos) (by exact_mod_cast hm0_nn)
      (fun i => pow_nonneg (abs_nonneg _) 14) hcap0 (hsumm 0 14 (by omega)) hm0' (r := 8) (by omega)
    have hS0 : ∑' i, lam 0 i ^ 112 ≤ (cappedMassQ m0 lo14_hi 8 : ℝ) := by
      have hrew : ∀ i, lam 0 i ^ 112 = (|lam 0 i| ^ 14) ^ 8 := fun i => by
        rw [show (112 : ℕ) = 14 * 8 by rfl, pow_mul, hpow14]
      simp_rw [hrew]; rw [cappedMassQ_cast]; exact hcm0.2
    have hO8 := hother 8 (by omega)
    have hZ112_eq := hZ_even 112 ⟨56, by omega⟩ (by omega)
    have hlt1 : ((cappedMassQ m0 lo14_hi 8 +
        (2 * cappedMassQ m1 c14_1 8 + cappedMassQ m2 c14_2 8 + 2 * cappedMassQ m3 c14_3 8) : ℚ) : ℝ) < 1 := by
      exact_mod_cast hdom_lt1
    push_cast at hlt1 hO8
    linarith
  rcases hex_dom with ⟨i₀, hi₀⟩
  refine ⟨i₀, hi₀, fun r hr => ?_⟩
  classical
  let tRem : ι 0 → ℝ := fun i => if i = i₀ then 0 else |lam 0 i| ^ 14
  have htRem_nn : ∀ i, 0 ≤ tRem i := fun i => by dsimp [tRem]; split_ifs <;> positivity
  have htRem_s : Summable tRem :=
    Summable.of_nonneg_of_le htRem_nn (fun i => by dsimp [tRem]; split_ifs <;> [positivity; exact le_rfl])
      (hsumm 0 14 (by omega))
  have htRem_sum : ∑' i, tRem i ≤ ((m0 - lo14_lo : ℚ) : ℝ) := by
    have hadd : (∑' i, tRem i) + |lam 0 i₀| ^ 14 = ∑' i, |lam 0 i| ^ 14 := by
      have hpt : ∀ i, tRem i + (if i = i₀ then |lam 0 i₀| ^ 14 else 0) = |lam 0 i| ^ 14 := fun i => by
        dsimp [tRem]; by_cases h : i = i₀ <;> simp [h]
      have h1s : Summable (fun i : ι 0 => if i = i₀ then |lam 0 i₀| ^ 14 else 0) :=
        (hasSum_ite_eq i₀ (|lam 0 i₀| ^ 14)).summable
      have hsum_add := htRem_s.tsum_add h1s
      simp_rw [hpt] at hsum_add; rw [tsum_ite_eq] at hsum_add; exact hsum_add.symm
    have hi₀_14 : (lo14_lo : ℝ) ≤ |lam 0 i₀| ^ 14 :=
      le_trans (by exact_mod_cast hlo_lo_le) (pow_le_pow_left₀ (by exact_mod_cast hlo_pos.le) hi₀.le 14)
    push_cast; linarith
  have hdiff_nn : 0 ≤ ((m0 - lo14_lo : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ m0 - lo14_lo := sub_nonneg.mpr hm0_ge
    exact_mod_cast this
  have huncap := uncapped_mass_tsum tRem hdiff_nn htRem_nn htRem_s htRem_sum hr
  have hJ_split : (∑' i, lam 0 i ^ (14 * r)) - |lam 0 i₀| ^ (14 * r) = ∑' i, tRem i ^ r := by
    have hpt : ∀ i, tRem i ^ r + (if i = i₀ then |lam 0 i₀| ^ (14 * r) else 0) = lam 0 i ^ (14 * r) := fun i => by
      dsimp [tRem]
      by_cases h : i = i₀
      · subst h
        simp only [↓reduceIte, zero_pow (by omega : r ≠ 0), zero_add]
        rw [pow_mul, ← hpow14 (lam 0 i), ← pow_mul]
      · simp only [h, ↓reduceIte, add_zero]
        rw [pow_mul, ← hpow14 (lam 0 i), ← pow_mul]
    have h1s : Summable (fun i : ι 0 => if i = i₀ then |lam 0 i₀| ^ (14 * r) else 0) :=
      (hasSum_ite_eq i₀ (|lam 0 i₀| ^ (14 * r))).summable
    have hsum_add := huncap.1.tsum_add h1s
    simp_rw [hpt] at hsum_add; rw [tsum_ite_eq] at hsum_add; linarith
  have hZ_eq := hZ_even (14 * r) ⟨7 * r, by omega⟩ (by omega)
  have hO := hother r hr
  push_cast at huncap hO ⊢
  linarith [huncap.2]

/-- Four-round bootstrap step helper `(56, 22) → (896, 352)` from exact `ℚ` inequalities. -/
private lemma four_rounds_to_896_352 (sys : PuritySystem1D)
    (p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 : ℚ)
    (hp0_0 : 0 ≤ p0) (hp0_1 : p0 < 1) (hq0_0 : 0 ≤ q0) (hq0_1 : q0 < 1)
    (hp1_0 : 0 ≤ p1) (hp1_1 : p1 < 1) (hq1_0 : 0 ≤ q1) (hq1_1 : q1 < 1)
    (hp2_0 : 0 ≤ p2) (hp2_1 : p2 < 1) (hq2_0 : 0 ≤ q2) (hq2_1 : q2 < 1)
    (hp3_0 : 0 ≤ p3) (hp3_1 : p3 < 1) (hq3_0 : 0 ≤ q3) (hq3_1 : q3 < 1)
    (hp4_lt : p4 < 1 / 100) (hq4_lt : q4 < 1 / 100)
    (hup1 : fQ (1 - (1 - p0) ^ 2 * (1 - q0)) ≤ p1) (huq1 : fQ (1 - (1 - q0) ^ 2 * (1 - p1)) ≤ q1)
    (hup2 : fQ (1 - (1 - p1) ^ 2 * (1 - q1)) ≤ p2) (huq2 : fQ (1 - (1 - q1) ^ 2 * (1 - p2)) ≤ q2)
    (hup3 : fQ (1 - (1 - p2) ^ 2 * (1 - q2)) ≤ p3) (huq3 : fQ (1 - (1 - q2) ^ 2 * (1 - p3)) ≤ q3)
    (hup4 : fQ (1 - (1 - p3) ^ 2 * (1 - q3)) ≤ p4) (huq4 : fQ (1 - (1 - q3) ^ 2 * (1 - p4)) ≤ q4)
    (hS0 : 1 - sys.S 56 (22 : ℝ) ≤ (p0 : ℝ))
    (hT0 : 1 - sys.T 112 (22 : ℝ) ≤ (q0 : ℝ)) :
    1 - sys.S 896 (352 : ℝ) ≤ (1 / 100 : ℝ) ∧
    1 - sys.T 1792 (352 : ℝ) ≤ (1 / 100 : ℝ) := by
  have step : ∀ {n : ℕ} {b : ℝ} {p q p' q' : ℚ},
      Even n → 4 ≤ n → 0 < b →
      0 ≤ p → p < 1 → 0 ≤ q → q < 1 → p' < 1 →
      fQ (1 - (1 - p) ^ 2 * (1 - q)) ≤ p' →
      fQ (1 - (1 - q) ^ 2 * (1 - p')) ≤ q' →
      1 - sys.S n b ≤ (p : ℝ) → 1 - sys.T (2 * n) b ≤ (q : ℝ) →
      1 - sys.S (2 * n) (2 * b) ≤ (p' : ℝ) ∧ 1 - sys.T (4 * n) (2 * b) ≤ (q' : ℝ) := by
    intro n b p q p' q' hn h4 hb hp0 hp1 hq0 hq1 hp'1 hfp hfq hS hT
    have hp'_R : purityUpdate (1 - (1 - (p : ℝ)) ^ 2 * (1 - (q : ℝ))) ≤ (p' : ℝ) := by
      have hcast : ((fQ (1 - (1 - p) ^ 2 * (1 - q)) : ℚ) : ℝ) ≤ (p' : ℝ) := by exact_mod_cast hfp
      rw [fQ_cast] at hcast; push_cast at hcast; exact hcast
    have hq'_R : purityUpdate (1 - (1 - (q : ℝ)) ^ 2 * (1 - (p' : ℝ))) ≤ (q' : ℝ) := by
      have hcast : ((fQ (1 - (1 - q) ^ 2 * (1 - p')) : ℚ) : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hfq
      rw [fQ_cast] at hcast; push_cast at hcast; exact hcast
    exact sys.rounded_coupled_update hn h4 hb
      (by exact_mod_cast hp0) (by exact_mod_cast hp1)
      (by exact_mod_cast hq0) (by exact_mod_cast hq1)
      (by exact_mod_cast hp'1) hS hT hp'_R hq'_R
  have r1 := step (n := 56) (b := 22) ⟨28, by omega⟩ (by omega) (by norm_num) hp0_0 hp0_1 hq0_0 hq0_1 hp1_1 hup1 huq1 hS0 hT0
  have r2 := step (n := 112) (b := 44) ⟨56, by omega⟩ (by omega) (by norm_num) hp1_0 hp1_1 hq1_0 hq1_1 hp2_1 hup2 huq2
    (by convert r1.1 using 2; norm_num) (by convert r1.2 using 2; norm_num)
  have r3 := step (n := 224) (b := 88) ⟨112, by omega⟩ (by omega) (by norm_num) hp2_0 hp2_1 hq2_0 hq2_1 hp3_1 hup3 huq3
    (by convert r2.1 using 2; norm_num) (by convert r2.2 using 2; norm_num)
  have hp4_1 : p4 < 1 := by linarith
  have r4 := step (n := 448) (b := 176) ⟨224, by omega⟩ (by omega) (by norm_num) hp3_0 hp3_1 hq3_0 hq3_1 hp4_1 hup4 huq4
    (by convert r3.1 using 2; norm_num) (by convert r3.2 using 2; norm_num)
  have hp4R : (p4 : ℝ) < (1 / 100 : ℝ) := by
    have h : (p4 : ℝ) < ((1 / 100 : ℚ) : ℝ) := by exact_mod_cast hp4_lt
    norm_num at h; exact h
  have hq4R : (q4 : ℝ) < (1 / 100 : ℝ) := by
    have h : (q4 : ℝ) < ((1 / 100 : ℚ) : ℝ) := by exact_mod_cast hq4_lt
    norm_num at h; exact h
  constructor
  · have h := r4.1; norm_num at h; linarith
  · have h := r4.2; norm_num at h; linarith

/-- Helper: unpack `checkSubBoot4` directly into `four_rounds_to_896_352`. -/
private lemma four_rounds_of_checkSubBoot4 (sys : PuritySystem1D) (c : SubChordCert)
    (hBoot4C : checkSubBoot4 c = true)
    (hS0 : 1 - sys.S 56 (22 : ℝ) ≤ (c.p0 : ℝ))
    (hT0 : 1 - sys.T 112 (22 : ℝ) ≤ (c.q0 : ℝ)) :
    1 - sys.S 896 (352 : ℝ) ≤ (1 / 100 : ℝ) ∧
    1 - sys.T 1792 (352 : ℝ) ≤ (1 / 100 : ℝ) := by
  unfold checkSubBoot4 at hBoot4C
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hBoot4C
  rcases hBoot4C with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0_0, hp0_1⟩, hq0_0⟩, hq0_1⟩,
    hp1_0⟩, hp1_1⟩, hq1_0⟩, hq1_1⟩,
    hp2_0⟩, hp2_1⟩, hq2_0⟩, hq2_1⟩,
    hp3_0⟩, hp3_1⟩, hq3_0⟩, hq3_1⟩,
    hp4_lt⟩, hq4_lt⟩,
    hup1⟩, huq1⟩, hup2⟩, huq2⟩, hup3⟩, huq3⟩, hup4⟩, huq4⟩
  exact four_rounds_to_896_352 sys c.p0 c.q0 c.p1 c.q1 c.p2 c.q2 c.p3 c.q3 c.p4 c.q4
    hp0_0 hp0_1 hq0_0 hq0_1 hp1_0 hp1_1 hq1_0 hq1_1 hp2_0 hp2_1 hq2_0 hq2_1 hp3_0 hp3_1 hq3_0 hq3_1
    hp4_lt hq4_lt hup1 huq1 hup2 huq2 hup3 huq3 hup4 huq4 hS0 hT0

/-- Helper: unpack `checkSubBoot5` directly into 5-round purity bounds at `(1792, 704)`. -/
private lemma five_rounds_of_checkSubBoot5 (sys : PuritySystem1D) (c : SubChordCert) (p5 q5 : ℚ)
    (hBoot5C : checkSubBoot5 c p5 q5 = true)
    (hS0 : 1 - sys.S 56 (22 : ℝ) ≤ (c.p0 : ℝ))
    (hT0 : 1 - sys.T 112 (22 : ℝ) ≤ (c.q0 : ℝ)) :
    1 - sys.S 1792 (704 : ℝ) ≤ (1 / 100 : ℝ) ∧
    1 - sys.T 3584 (704 : ℝ) ≤ (1 / 100 : ℝ) := by
  unfold checkSubBoot5 at hBoot5C
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hBoot5C
  rcases hBoot5C with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0_0, hp0_1⟩, hq0_0⟩, hq0_1⟩,
    hp1_0⟩, hp1_1⟩, hq1_0⟩, hq1_1⟩,
    hp2_0⟩, hp2_1⟩, hq2_0⟩, hq2_1⟩,
    hp3_0⟩, hp3_1⟩, hq3_0⟩, hq3_1⟩,
    hp4_0⟩, hp4_1⟩, hq4_0⟩, hq4_1⟩,
    hp5_lt⟩, hq5_lt⟩,
    hup1⟩, huq1⟩, hup2⟩, huq2⟩, hup3⟩, huq3⟩, hup4⟩, huq4⟩, hup5⟩, huq5⟩
  have step : ∀ {n : ℕ} {b : ℝ} {p q p' q' : ℚ},
      Even n → 4 ≤ n → 0 < b →
      0 ≤ p → p < 1 → 0 ≤ q → q < 1 → p' < 1 →
      fQ (1 - (1 - p) ^ 2 * (1 - q)) ≤ p' →
      fQ (1 - (1 - q) ^ 2 * (1 - p')) ≤ q' →
      1 - sys.S n b ≤ (p : ℝ) → 1 - sys.T (2 * n) b ≤ (q : ℝ) →
      1 - sys.S (2 * n) (2 * b) ≤ (p' : ℝ) ∧ 1 - sys.T (4 * n) (2 * b) ≤ (q' : ℝ) := by
    intro n b p q p' q' hn h4 hb hp0 hp1 hq0 hq1 hp'1 hfp hfq hS hT
    have hp'_R : purityUpdate (1 - (1 - (p : ℝ)) ^ 2 * (1 - (q : ℝ))) ≤ (p' : ℝ) := by
      have hcast : ((fQ (1 - (1 - p) ^ 2 * (1 - q)) : ℚ) : ℝ) ≤ (p' : ℝ) := by exact_mod_cast hfp
      rw [fQ_cast] at hcast; push_cast at hcast; exact hcast
    have hq'_R : purityUpdate (1 - (1 - (q : ℝ)) ^ 2 * (1 - (p' : ℝ))) ≤ (q' : ℝ) := by
      have hcast : ((fQ (1 - (1 - q) ^ 2 * (1 - p')) : ℚ) : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hfq
      rw [fQ_cast] at hcast; push_cast at hcast; exact hcast
    exact sys.rounded_coupled_update hn h4 hb
      (by exact_mod_cast hp0) (by exact_mod_cast hp1)
      (by exact_mod_cast hq0) (by exact_mod_cast hq1)
      (by exact_mod_cast hp'1) hS hT hp'_R hq'_R
  have r1 := step (n := 56) (b := 22) ⟨28, by omega⟩ (by omega) (by norm_num) hp0_0 hp0_1 hq0_0 hq0_1 hp1_1 hup1 huq1 hS0 hT0
  have r2 := step (n := 112) (b := 44) ⟨56, by omega⟩ (by omega) (by norm_num) hp1_0 hp1_1 hq1_0 hq1_1 hp2_1 hup2 huq2
    (by convert r1.1 using 2; norm_num) (by convert r1.2 using 2; norm_num)
  have r3 := step (n := 224) (b := 88) ⟨112, by omega⟩ (by omega) (by norm_num) hp2_0 hp2_1 hq2_0 hq2_1 hp3_1 hup3 huq3
    (by convert r2.1 using 2; norm_num) (by convert r2.2 using 2; norm_num)
  have r4 := step (n := 448) (b := 176) ⟨224, by omega⟩ (by omega) (by norm_num) hp3_0 hp3_1 hq3_0 hq3_1 hp4_1 hup4 huq4
    (by convert r3.1 using 2; norm_num) (by convert r3.2 using 2; norm_num)
  have hp5_1 : p5 < 1 := by linarith
  have r5 := step (n := 896) (b := 352) ⟨448, by omega⟩ (by omega) (by norm_num) hp4_0 hp4_1 hq4_0 hq4_1 hp5_1 hup5 huq5
    (by convert r4.1 using 2; norm_num) (by convert r4.2 using 2; norm_num)
  have hp5R : (p5 : ℝ) < (1 / 100 : ℝ) := by
    have h : (p5 : ℝ) < ((1 / 100 : ℚ) : ℝ) := by exact_mod_cast hp5_lt
    norm_num at h; exact h
  have hq5R : (q5 : ℝ) < (1 / 100 : ℝ) := by
    have h : (q5 : ℝ) < ((1 / 100 : ℚ) : ℝ) := by exact_mod_cast hq5_lt
    norm_num at h; exact h
  constructor
  · have h := r5.1; norm_num at h; linarith
  · have h := r5.2; norm_num at h; linarith

/-- Helper: extract 14th-power caps for all 4 sectors from `checkSubRays` + `checkSubPows`. -/
private lemma caps14_of_checkSubRays {ι : Fin 4 → Type*} (lam : ∀ sec : Fin 4, ι sec → ℝ)
    (D0 D1 a1 tLo tHi : ℚ) (b : ℕ) (tbl0 tbl1 : AnchorTable) (sides : SideTable)
    (rays : List (ℤ × ℚ × List ℤ)) (lo lo14_lo lo14_hi c0 c1 c2 c3 : ℚ)
    (hRays : checkSubRays D0 D1 a1 tLo tHi b tbl0 tbl1 sides rays = true)
    (hPows : checkSubPows rays lo lo14_lo lo14_hi c0 c1 c2 c3 = true)
    (hsumm : ∀ sec : Fin 4, ∀ n : ℕ, 4 ≤ n → Summable (fun i => |lam sec i| ^ n))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hmom : ∀ sec : Fin 4, ∀ n : ℕ, 4 ≤ n → n ≤ 14 →
      let ((ml0, mh0), (ml1, mh1)) := sectorAffineBounds D0 D1 a1 tLo tHi b tbl0 tbl1 sides sec n
      (1 - s) * (ml0 : ℝ) + s * (ml1 : ℝ) ≤ (∑' i, lam sec i ^ n) ∧
        (∑' i, lam sec i ^ n) ≤ (1 - s) * (mh0 : ℝ) + s * (mh1 : ℝ)) :
    (∀ i, |lam 0 i| ^ 14 ≤ (c0 : ℝ)) ∧
    (∀ i, |lam 1 i| ^ 14 ≤ (c1 : ℝ)) ∧
    (∀ i, |lam 2 i| ^ 14 ≤ (c2 : ℝ)) ∧
    (∀ i, |lam 3 i| ^ 14 ≤ (c3 : ℝ)) ∧
    (0 < lo ∧ 0 < lo14_lo ∧ 0 < lo14_hi ∧ lo14_lo ≤ lo ^ 14 ∧ lo ^ 14 ≤ lo14_hi ∧
      0 < c1 ∧ 0 < c2 ∧ 0 < c3) := by
  unfold checkSubRays at hRays
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hRays
  rcases hRays with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs0', hs1'⟩, hs2'⟩, hs3'⟩, hs4'⟩, hs5'⟩, hs6'⟩, hs7'⟩,
    hr0⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hr6⟩, hr7⟩
  unfold checkSubPows at hPows
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hPows
  rcases hPows with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo_pos, hlolo_pos⟩, hlohi_pos⟩, hlo_lo⟩, hlo_hi⟩,
    hc1_pos⟩, hc2_pos⟩, hc3_pos⟩, hc0_le⟩, hc1_le⟩, hc2_le⟩, hc3_le⟩
  refine ⟨
    fun i => (pow_le_pow_left₀ (abs_nonneg _) (affine_sector_abs_lt (lam 0) D0 D1 a1 tLo tHi b tbl0 tbl1 sides 0 _ _ hs0' hs1' hr0 hr1 (hsumm 0) hs0 hs1 (hmom 0) i).le 14).trans (by exact_mod_cast hc0_le),
    fun i => (pow_le_pow_left₀ (abs_nonneg _) (affine_sector_abs_lt (lam 1) D0 D1 a1 tLo tHi b tbl0 tbl1 sides 1 _ _ hs2' hs3' hr2 hr3 (hsumm 1) hs0 hs1 (hmom 1) i).le 14).trans (by exact_mod_cast hc1_le),
    fun i => (pow_le_pow_left₀ (abs_nonneg _) (affine_sector_abs_lt (lam 2) D0 D1 a1 tLo tHi b tbl0 tbl1 sides 2 _ _ hs4' hs5' hr4 hr5 (hsumm 2) hs0 hs1 (hmom 2) i).le 14).trans (by exact_mod_cast hc2_le),
    fun i => (pow_le_pow_left₀ (abs_nonneg _) (affine_sector_abs_lt (lam 3) D0 D1 a1 tLo tHi b tbl0 tbl1 sides 3 _ _ hs6' hs7' hr6 hr7 (hsumm 3) hs0 hs1 (hmom 3) i).le 14).trans (by exact_mod_cast hc3_le),
    ⟨hlo_pos, hlolo_pos, hlohi_pos, hlo_lo, hlo_hi, hc1_pos, hc2_pos, hc3_pos⟩⟩

/-- Predicate stating that `tbl` encloses `(Z_spin1, Z_V_spin1)` at `(D, a, b)` for all `n ∈ [4..14]`, `g ∈ Fin 4`. -/
def AnchorEnclosed (D a : ℚ) (b : ℕ) (tbl : AnchorTable) : Prop :=
  ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 → ∀ g : Fin 4,
    let e := getEntry tbl n g
    (e.zLo : ℝ) ≤ Z_spin1 n (by omega) (D : ℝ) (a : ℝ) (seamMat g) (b : ℝ) ∧
    Z_spin1 n (by omega) (D : ℝ) (a : ℝ) (seamMat g) (b : ℝ) ≤ (e.zHi : ℝ) ∧
    (e.vLo : ℝ) ≤ Z_V_spin1 n (by omega) (D : ℝ) (a : ℝ) (seamMat g) (b : ℝ) ∧
    Z_V_spin1 n (by omega) (D : ℝ) (a : ℝ) (seamMat g) (b : ℝ) ≤ (e.vHi : ℝ)

private lemma purity_of_dom_tail {Z56 Z112 dom56 lo56 tail56 p0 : ℝ}
    (hZ56 : 0 < Z56) (hlo56 : 0 < lo56) (hdom56_ge : lo56 ≤ dom56) (htail_nn : 0 ≤ tail56)
    (hres : Z56 - dom56 ≤ tail56) (hZ112 : dom56 ^ 2 ≤ Z112)
    (hp : 1 - (1 + tail56 / lo56)⁻¹ ^ 2 ≤ p0) :
    1 - Z112 / Z56 ^ 2 ≤ p0 := by
  have hdom56 : 0 < dom56 := lt_of_lt_of_le hlo56 hdom56_ge
  have hrat_le : Z56 / dom56 ≤ 1 + tail56 / lo56 := by
    have h1 : Z56 / dom56 = 1 + (Z56 - dom56) / dom56 := by
      rw [sub_div, div_self hdom56.ne']; ring
    rw [h1]
    have h2 := div_le_div_of_nonneg_right hres hdom56.le
    have h3 := div_le_div_of_nonneg_left htail_nn hlo56 hdom56_ge
    linarith only [h2, h3]
  have hinv1 : (1 + tail56 / lo56)⁻¹ ≤ dom56 / Z56 := by
    rw [← inv_div Z56 dom56]
    exact inv_anti₀ (div_pos hZ56 hdom56) hrat_le
  have hS_ge : (1 + tail56 / lo56)⁻¹ ^ 2 ≤ Z112 / Z56 ^ 2 := by
    have hsq : (dom56 / Z56) ^ 2 ≤ Z112 / Z56 ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right hZ112 (pow_nonneg hZ56.le 2)
    exact (pow_le_pow_left₀ (by positivity) hinv1 2).trans hsq
  linarith only [hS_ge, hp]

set_option maxHeartbeats 1200000 in
/-- Shared initialization lemma: extracts `1 - sys.S 56 22 ≤ c.p0` and `1 - sys.T 112 22 ≤ c.q0`
for every real `D` in the sub-chord `[D0 + tLo*(D1 - D0), D0 + tHi*(D1 - D0)]`, given a pointwise
variational trial bound at `L = 112` on `[c.D0, c.D1]`. -/
private lemma subchord_init_purities
    (tbl0_14 tbl1_14 tbl0_22 tbl1_22 : AnchorTable) (c : SubChordCert)
    (hinit : checkSubChordInitD4 tbl0_14 tbl1_14 tbl0_22 tbl1_22 c = true)
    (hE0_14 : AnchorEnclosed c.D0 (c.a0 + c.a1 * c.D0) 14 tbl0_14)
    (hE1_14 : AnchorEnclosed c.D1 (c.a0 + c.a1 * c.D1) 14 tbl1_14)
    (hE0_22 : AnchorEnclosed c.D0 (c.a0 + c.a1 * c.D0) 22 tbl0_22)
    (hE1_22 : AnchorEnclosed c.D1 (c.a0 + c.a1 * c.D1) 22 tbl1_22)
    (hvar : ∀ (n_t : ℕ) (hnt : n_t = 112) (D' : ℝ), (c.D0 : ℝ) ≤ D' → D' ≤ (c.D1 : ℝ) →
      ∃ ψ : Spin1Cfg n_t → ℝ, 0 < dotProduct ψ ψ ∧
        dotProduct ψ ((H_spin1 n_t (by omega) D' rotI).mulVec ψ) +
          (((c.a0 : ℝ) + (c.a1 : ℝ) * D') * (n_t : ℝ)) * dotProduct ψ ψ ≤ 0)
    (D : ℝ) (hDlo : ((c.D0 + c.tLo * (c.D1 - c.D0) : ℚ) : ℝ) ≤ D)
    (hDhi : D ≤ ((c.D0 + c.tHi * (c.D1 - c.D0) : ℚ) : ℝ)) :
    let sys := spin1SpectralSystem D ((c.a0 : ℝ) + (c.a1 : ℝ) * D)
    1 - sys.toPuritySystem1D.S 56 (22 : ℝ) ≤ (c.p0 : ℝ) ∧
    1 - sys.toPuritySystem1D.T 112 (22 : ℝ) ≤ (c.q0 : ℝ) := by
  unfold checkSubChordInitD4 at hinit
  simp only [Bool.and_eq_true] at hinit
  rcases hinit with ⟨⟨⟨⟨⟨hDomC, hRays14C⟩, hRays22C⟩, hPows14C⟩, hPows22C⟩, hDomInitC⟩
  unfold checkSubDomain at hDomC
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hDomC
  rcases hDomC with ⟨⟨⟨hD01, htLo0⟩, htLoHi⟩, htHi1⟩
  -- Parameterize `D` by `s ∈ [0, 1]` on `[tLo, tHi]`
  have hD01R : (0 : ℝ) < (c.D1 : ℝ) - (c.D0 : ℝ) := by
    have hlt : (c.D0 : ℝ) < (c.D1 : ℝ) := by exact_mod_cast hD01
    linarith only [hlt]
  have htLH_R : (0 : ℝ) < (c.tHi : ℝ) - (c.tLo : ℝ) := by
    have hlt : (c.tLo : ℝ) < (c.tHi : ℝ) := by exact_mod_cast htLoHi
    linarith only [hlt]
  have hsub_pos : 0 < ((c.tHi : ℝ) - (c.tLo : ℝ)) * ((c.D1 : ℝ) - (c.D0 : ℝ)) := mul_pos htLH_R hD01R
  set s : ℝ := (D - ((c.D0 : ℝ) + (c.tLo : ℝ) * ((c.D1 : ℝ) - (c.D0 : ℝ)))) /
      (((c.tHi : ℝ) - (c.tLo : ℝ)) * ((c.D1 : ℝ) - (c.D0 : ℝ)))
  have hDlo' : (c.D0 : ℝ) + (c.tLo : ℝ) * ((c.D1 : ℝ) - (c.D0 : ℝ)) ≤ D := by
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub] using hDlo
  have hDhi' : D ≤ (c.D0 : ℝ) + (c.tHi : ℝ) * ((c.D1 : ℝ) - (c.D0 : ℝ)) := by
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub] using hDhi
  have hs0 : 0 ≤ s := div_nonneg (by linarith only [hDlo']) hsub_pos.le
  have hs1 : s ≤ 1 := (div_le_one hsub_pos).mpr (by linarith only [hDhi'])
  set t : ℝ := (1 - s) * (c.tLo : ℝ) + s * (c.tHi : ℝ)
  have hD_eq : D = (1 - t) * (c.D0 : ℝ) + t * (c.D1 : ℝ) := by
    dsimp [t, s]; field_simp [hsub_pos.ne']; ring
  have hD_in0 : (c.D0 : ℝ) ≤ D := by
    have ht0 : (0 : ℝ) ≤ (c.tLo : ℝ) := by exact_mod_cast htLo0
    nlinarith only [hDlo', ht0, hD01R]
  have hD_in1 : D ≤ (c.D1 : ℝ) := by
    have ht1 : (c.tHi : ℝ) ≤ 1 := by exact_mod_cast htHi1
    nlinarith only [hDhi', ht1, hD01R]
  -- Concrete `SpectralSystem1D` at `(D, a(D))`
  set aD : ℝ := (c.a0 : ℝ) + (c.a1 : ℝ) * D
  let sys := spin1SpectralSystem D aD
  rcases spin1_D4_sector_moments D aD (b := 14) (by norm_num) with
    ⟨lam14, hsumm14, h14I_eq, h14Z_eq, h14X_eq, h14F_eq⟩
  rcases spin1_D4_sector_moments D aD (b := 22) (by norm_num) with
    ⟨lam22, hsumm22, h22I_eq, h22Z_eq, h22X_eq, h22F_eq⟩
  -- Variational trial at `L = 112` via pointwise `hvar` (with opaque `n_t` to avoid concrete `Fin 112` unfolding)
  have htrial : ∃ k : Fin (sys.d 112), sys.E 112 k + sys.a * (112 : ℝ) ≤ 0 := by
    have go : ∀ (n_t : ℕ), n_t = 112 → ∃ k : Fin (sys.d n_t), sys.E n_t k + sys.a * (n_t : ℝ) ≤ 0 := by
      intro n_t hnt
      rcases hvar n_t hnt D hD_in0 hD_in1 with ⟨ψ, hψ_nz, hψ_le⟩
      rcases exists_eig_le_of_rayleigh (by omega) D aD rotI ψ hψ_nz hψ_le with ⟨kt, hkt⟩
      exact ⟨Fintype.equivFin (Spin1Cfg n_t) kt, by simpa [sys, spin1SpectralSystem, show 3 ≤ n_t by omega] using hkt⟩
    exact go 112 rfl
  have hZ112_ge1 : ∀ bR : ℝ, 0 < bR → 1 ≤ sys.Z 112 bR := fun bR hbR => by
    rcases htrial with ⟨k, hk⟩
    have hZeq : sys.Z 112 bR = ∑ j : Fin (sys.d 112), Real.exp (-bR * (sys.E 112 j + sys.a * (112 : ℝ))) :=
      sys.Z_eq 112 bR ⟨56, by omega⟩ (by omega) hbR
    rw [hZeq]
    exact (Real.one_le_exp (by nlinarith only [hbR, hk])).trans
      (Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ k))
  -- Sector moment affine bounds at `b = 14` and `b = 22`
  have hmom_of_Z : ∀ (b : ℕ) (tbl0 tbl1 : AnchorTable) (sides : SideTable)
      (hE0 : AnchorEnclosed c.D0 (c.a0 + c.a1 * c.D0) b tbl0)
      (hE1 : AnchorEnclosed c.D1 (c.a0 + c.a1 * c.D1) b tbl1)
      (lam : Fin 4 → ℕ → ℝ)
      (hI : ∀ n : ℕ, ∀ hn : 4 ≤ n, Z_spin1 n (by omega) D aD rotI (b : ℝ) =
        (∑' i, lam 0 i ^ n) + 2 * (∑' i, lam 1 i ^ n) + (∑' i, lam 2 i ^ n) + 2 * (∑' i, lam 3 i ^ n))
      (hZ : ∀ n : ℕ, ∀ hn : 4 ≤ n, Z_spin1 n (by omega) D aD rotZ (b : ℝ) =
        (∑' i, lam 0 i ^ n) + 2 * (∑' i, lam 1 i ^ n) + (∑' i, lam 2 i ^ n) - 2 * (∑' i, lam 3 i ^ n))
      (hX : ∀ n : ℕ, ∀ hn : 4 ≤ n, Z_spin1 n (by omega) D aD rotX (b : ℝ) =
        (∑' i, lam 0 i ^ n) - (∑' i, lam 2 i ^ n))
      (hF : ∀ n : ℕ, ∀ hn : 4 ≤ n, Z_spin1 n (by omega) D aD rotF (b : ℝ) =
        (∑' i, lam 0 i ^ n) - 2 * (∑' i, lam 1 i ^ n) + (∑' i, lam 2 i ^ n)),
      ∀ sec : Fin 4, ∀ n : ℕ, 4 ≤ n → n ≤ 14 →
        let ((ml0, mh0), (ml1, mh1)) := sectorAffineBounds c.D0 c.D1 c.a1 c.tLo c.tHi b tbl0 tbl1 sides sec n
        (1 - s) * (ml0 : ℝ) + s * (ml1 : ℝ) ≤ (∑' i, lam sec i ^ n) ∧
          (∑' i, lam sec i ^ n) ≤ (1 - s) * (mh0 : ℝ) + s * (mh1 : ℝ) := by
    intro b tbl0 tbl1 sides hE0 hE1 lam hI hZ hX hF sec n hn4 hn14
    refine sector_affine_sandwich c.D0 c.D1 c.a1 c.tLo c.tHi b n hn4 hn14 tbl0 tbl1 sides sec
      (fun g => Z_spin1 n (by omega) D aD (seamMat g) (b : ℝ)) (∑' i, lam sec i ^ n) hs0 hs1 ?_ ?_
    · intro g
      have h0 := hE0 n hn4 hn14 g
      have h1 := hE1 n hn4 hn14 g
      have hsw := Z_spin1_affine_sandwich n hn4 c.D0 c.D1 c.a0 c.a1 c.tLo c.tHi hD01 htLo0 htLoHi htHi1
        b g (getEntry tbl0 n g) (getEntry tbl1 n g) (getSide sides n g)
        h0.1 h0.2.1 h0.2.2.2 h1.1 h1.2.1 h1.2.2.1 hs0 hs1
      have hD_raw : (1 - ((1 - s) * (c.tLo : ℝ) + s * (c.tHi : ℝ))) * (c.D0 : ℝ) +
          ((1 - s) * (c.tLo : ℝ) + s * (c.tHi : ℝ)) * (c.D1 : ℝ) = D := hD_eq.symm
      dsimp only at hsw
      rw [hD_raw] at hsw
      exact hsw
    · rw [Fin.sum_univ_four]
      have hIn := hI n hn4; have hZn := hZ n hn4; have hXn := hX n hn4; have hFn := hF n hn4
      fin_cases sec <;> (simp only [d4Weight, seamMat]; push_cast; linarith only [hIn, hZn, hXn, hFn])
  have hmom14 := hmom_of_Z 14 tbl0_14 tbl1_14 c.sides14 hE0_14 hE1_14 lam14
    (by simpa using h14I_eq) (by simpa using h14Z_eq) (by simpa using h14X_eq) (by simpa using h14F_eq)
  have hmom22 := hmom_of_Z 22 tbl0_22 tbl1_22 c.sides22 hE0_22 hE1_22 lam22
    (by simpa using h22I_eq) (by simpa using h22Z_eq) (by simpa using h22X_eq) (by simpa using h22F_eq)
  -- Mass14 upper bounds
  have hmass_ub : ∀ (b : ℕ) (tbl0 tbl1 : AnchorTable) (sides : SideTable)
      (lam : Fin 4 → ℕ → ℝ)
      (hm : ∀ sec : Fin 4, ∀ n : ℕ, 4 ≤ n → n ≤ 14 →
        let ((ml0, mh0), (ml1, mh1)) := sectorAffineBounds c.D0 c.D1 c.a1 c.tLo c.tHi b tbl0 tbl1 sides sec n
        (1 - s) * (ml0 : ℝ) + s * (ml1 : ℝ) ≤ (∑' i, lam sec i ^ n) ∧
          (∑' i, lam sec i ^ n) ≤ (1 - s) * (mh0 : ℝ) + s * (mh1 : ℝ))
      (sec : Fin 4),
      ∑' i, lam sec i ^ 14 ≤ (sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi b tbl0 tbl1 sides sec : ℝ) := by
    intro b tbl0 tbl1 sides lam hm sec
    have h14 := (hm sec 14 (by omega) (by omega)).2
    unfold sectorMass14
    set p := sectorAffineBounds c.D0 c.D1 c.a1 c.tLo c.tHi b tbl0 tbl1 sides sec 14
    have hle0 : (p.1.2 : ℝ) ≤ ((max p.1.2 p.2.2 : ℚ) : ℝ) := by exact_mod_cast le_max_left p.1.2 p.2.2
    have hle1 : (p.2.2 : ℝ) ≤ ((max p.1.2 p.2.2 : ℚ) : ℝ) := by exact_mod_cast le_max_right p.1.2 p.2.2
    have h14' : ∑' i, lam sec i ^ 14 ≤ (1 - s) * (p.1.2 : ℝ) + s * (p.2.2 : ℝ) := h14
    change ∑' i, lam sec i ^ 14 ≤ ((max p.1.2 p.2.2 : ℚ) : ℝ)
    nlinarith only [h14', hle0, hle1, hs0, hs1]
  -- 14th-power caps cleanly via `caps14_of_checkSubRays`
  rcases caps14_of_checkSubRays lam14 c.D0 c.D1 c.a1 c.tLo c.tHi 14 tbl0_14 tbl1_14 c.sides14
      c.rays14 c.lo14 c.lo14_14_lo c.lo14_14_hi c.cap14_14_0 c.cap14_14_1 c.cap14_14_2 c.cap14_14_3
      hRays14C hPows14C hsumm14 hs0 hs1 hmom14 with
    ⟨hcap14_0, hcap14_1, hcap14_2, hcap14_3, hlo14_pos, _, hlo14hi_pos, hlo14_lo_le, hlo14_le_hi,
      hc14_1_pos, hc14_2_pos, hc14_3_pos⟩
  rcases caps14_of_checkSubRays lam22 c.D0 c.D1 c.a1 c.tLo c.tHi 22 tbl0_22 tbl1_22 c.sides22
      c.rays22 c.lo22 c.lo22_14_lo c.lo22_14_hi c.cap22_14_0 c.cap22_14_1 c.cap22_14_2 c.cap22_14_3
      hRays22C hPows22C hsumm22 hs0 hs1 hmom22 with
    ⟨_, hcap22_1, hcap22_2, hcap22_3, hlo22_pos, hlo22lo_pos, hlo22hi_pos, hlo22_lo_le, hlo22_le_hi,
      hc22_1_pos, hc22_2_pos, hc22_3_pos⟩
  -- Unpack `checkSubDomInit` (only 17 conjuncts!)
  unfold checkSubDomInit at hDomInitC
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hDomInitC
  rcases hDomInitC with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdom14, hm14_0_ge⟩, hdom22⟩, hm22_0_ge⟩,
    hU112_le⟩, hU112_gt1⟩, hrel_nn⟩, hpow11_7⟩,
    hp0_le⟩, hq0_le⟩, htail22_nn⟩,
    hm14_1_nn⟩, hm14_2_nn⟩, hm14_3_nn⟩, hm22_1_nn⟩, hm22_2_nn⟩, hm22_3_nn⟩
  have hZ14_even : ∀ n : ℕ, Even n → 4 ≤ n →
      sys.Z n 14 = (∑' i, lam14 0 i ^ n) + 2 * (∑' i, lam14 1 i ^ n) + (∑' i, lam14 2 i ^ n) + 2 * (∑' i, lam14 3 i ^ n) :=
    fun n hn h4 => by rw [spin1SpectralSystem_Z_eq _ _ hn h4 (by norm_num)]; exact h14I_eq n h4
  have hZ22_even : ∀ n : ℕ, Even n → 4 ≤ n →
      sys.Z n 22 = (∑' i, lam22 0 i ^ n) + 2 * (∑' i, lam22 1 i ^ n) + (∑' i, lam22 2 i ^ n) + 2 * (∑' i, lam22 3 i ^ n) :=
    fun n hn h4 => by rw [spin1SpectralSystem_Z_eq _ _ hn h4 (by norm_num)]; exact h22I_eq n h4
  -- Dominant eigenvalue & `Z_112(14) ≤ c.u112_ceil`
  have hdom14' := extract_dominant_and_tail_gen lam14 (fun n => sys.Z n 14)
    (sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 14 tbl0_14 tbl1_14 c.sides14 0)
    (sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 14 tbl0_14 tbl1_14 c.sides14 1)
    (sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 14 tbl0_14 tbl1_14 c.sides14 2)
    (sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 14 tbl0_14 tbl1_14 c.sides14 3)
    c.lo14 c.lo14_14_lo c.lo14_14_hi c.cap14_14_1 c.cap14_14_2 c.cap14_14_3
    hsumm14 hZ14_even
    (hmass_ub 14 tbl0_14 tbl1_14 c.sides14 lam14 hmom14 0)
    (hmass_ub 14 tbl0_14 tbl1_14 c.sides14 lam14 hmom14 1)
    (hmass_ub 14 tbl0_14 tbl1_14 c.sides14 lam14 hmom14 2)
    (hmass_ub 14 tbl0_14 tbl1_14 c.sides14 lam14 hmom14 3)
    hcap14_1 hcap14_2 hcap14_3 hc14_1_pos hc14_2_pos hc14_3_pos
    hlo14_pos hlo14hi_pos hlo14_lo_le hlo14_le_hi hm14_0_ge hm14_1_nn hm14_2_nn hm14_3_nn
    hdom14 (hZ112_ge1 14 (by norm_num))
  rcases hdom14' with ⟨i₀_14, _, htail14⟩
  have hZ112_le_U : sys.Z 112 14 ≤ (c.u112_ceil : ℝ) := by
    have ht8 := htail14 8 (by omega)
    rw [show 14 * 8 = 112 from rfl] at ht8
    have hc8 : |lam14 0 i₀_14| ^ 112 ≤ (c.cap14_14_0 : ℝ) ^ 8 := by
      rw [show (112 : ℕ) = 14 * 8 by rfl, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) 14) (hcap14_0 i₀_14) 8
    have hU_rat : ((c.cap14_14_0 ^ 8 +
        ((sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 14 tbl0_14 tbl1_14 c.sides14 0 - c.lo14_14_lo) ^ 8 +
         (2 * cappedMassQ (sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 14 tbl0_14 tbl1_14 c.sides14 1) c.cap14_14_1 8 +
          cappedMassQ (sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 14 tbl0_14 tbl1_14 c.sides14 2) c.cap14_14_2 8 +
          2 * cappedMassQ (sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 14 tbl0_14 tbl1_14 c.sides14 3) c.cap14_14_3 8)) : ℚ) : ℝ) ≤ (c.u112_ceil : ℝ) := by
      exact_mod_cast hU112_le
    push_cast at ht8 hU_rat
    linarith only [ht8, hc8, hU_rat]
  -- Temporal purity `1 - T(112, 22) ≤ c.q0`
  have hT112 : 1 - sys.toPuritySystem1D.T 112 22 ≤ (c.q0 : ℝ) := by
    rcases htrial with ⟨kt', hkt'⟩
    let E112 : Fin (sys.d 112) → ℝ := fun k => sys.E 112 k + sys.a * (112 : ℝ)
    have hd112 : 0 < sys.d 112 := sys.d_pos 112 ⟨56, by omega⟩ (by omega)
    rcases Finset.exists_min_image Finset.univ E112 ⟨⟨0, hd112⟩, Finset.mem_univ _⟩ with ⟨k₀, _, hk₀_min⟩
    have hE0_le : E112 k₀ ≤ 0 := le_trans (hk₀_min kt' (Finset.mem_univ kt')) hkt'
    have hZ14_sum : ∑ k : Fin (sys.d 112), Real.exp (-(14 : ℝ) * E112 k) ≤ (c.u112_ceil : ℝ) := by
      have hZeq : sys.Z 112 14 = ∑ k : Fin (sys.d 112), Real.exp (-(14 : ℝ) * E112 k) :=
        sys.Z_eq 112 14 ⟨56, by omega⟩ (by omega) (by norm_num)
      rw [← hZeq]; exact hZ112_le_U
    have htr := temp_transfer_14_22 E112 k₀ (fun k => hk₀_min k (Finset.mem_univ k)) hE0_le
      (U := (c.u112_ceil : ℝ)) (R := (c.relTail : ℝ))
      (by exact_mod_cast hU112_gt1) (by exact_mod_cast hrel_nn) hZ14_sum (by exact_mod_cast hpow11_7)
    have hTeq : sys.toPuritySystem1D.T 112 22 =
        (∑ k : Fin (sys.d 112), Real.exp (-44 * E112 k)) / (∑ k : Fin (sys.d 112), Real.exp (-22 * E112 k)) ^ 2 := by
      unfold PuritySystem1D.T
      change sys.Z 112 (2 * (22 : ℝ)) / (sys.Z 112 22) ^ 2 = _
      have h2b : 2 * (22 : ℝ) = 44 := by norm_num
      have hZ44 : sys.Z 112 44 = ∑ k : Fin (sys.d 112), Real.exp (-44 * E112 k) :=
        sys.Z_eq 112 44 ⟨56, by omega⟩ (by omega) (by norm_num)
      have hZ22 : sys.Z 112 22 = ∑ k : Fin (sys.d 112), Real.exp (-22 * E112 k) :=
        sys.Z_eq 112 22 ⟨56, by omega⟩ (by omega) (by norm_num)
      rw [h2b, hZ44, hZ22]
    have hq_rat : (1 : ℝ) - (1 + (c.relTail : ℝ))⁻¹ ^ 2 ≤ (c.q0 : ℝ) := by
      have hq : ((1 - (1 + c.relTail)⁻¹ ^ 2 : ℚ) : ℝ) ≤ (c.q0 : ℝ) := by exact_mod_cast hq0_le
      push_cast at hq; exact hq
    rw [hTeq]; linarith only [htr, hq_rat]
  -- Spatial purity `1 - S(56, 22) ≤ c.p0`
  have hS56 : 1 - sys.toPuritySystem1D.S 56 22 ≤ (c.p0 : ℝ) := by
    have hdom22' := extract_dominant_and_tail_gen lam22 (fun n => sys.Z n 22)
      (sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 22 tbl0_22 tbl1_22 c.sides22 0)
      (sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 22 tbl0_22 tbl1_22 c.sides22 1)
      (sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 22 tbl0_22 tbl1_22 c.sides22 2)
      (sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 22 tbl0_22 tbl1_22 c.sides22 3)
      c.lo22 c.lo22_14_lo c.lo22_14_hi c.cap22_14_1 c.cap22_14_2 c.cap22_14_3
      hsumm22 hZ22_even
      (hmass_ub 22 tbl0_22 tbl1_22 c.sides22 lam22 hmom22 0)
      (hmass_ub 22 tbl0_22 tbl1_22 c.sides22 lam22 hmom22 1)
      (hmass_ub 22 tbl0_22 tbl1_22 c.sides22 lam22 hmom22 2)
      (hmass_ub 22 tbl0_22 tbl1_22 c.sides22 lam22 hmom22 3)
      hcap22_1 hcap22_2 hcap22_3 hc22_1_pos hc22_2_pos hc22_3_pos
      hlo22_pos hlo22hi_pos hlo22_lo_le hlo22_le_hi hm22_0_ge hm22_1_nn hm22_2_nn hm22_3_nn
      hdom22 (hZ112_ge1 22 (by norm_num))
    rcases hdom22' with ⟨i₀, hi₀, htail22⟩
    have hpow14 : ∀ x : ℝ, x ^ 14 = |x| ^ 14 := fun x => by
      rw [show (14 : ℕ) = 2 * 7 by rfl, pow_mul, pow_mul, sq_abs]
    set tail56Q : ℚ := (sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 22 tbl0_22 tbl1_22 c.sides22 0 - c.lo22_14_lo) ^ 4 +
      (2 * cappedMassQ (sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 22 tbl0_22 tbl1_22 c.sides22 1) c.cap22_14_1 4 +
       cappedMassQ (sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 22 tbl0_22 tbl1_22 c.sides22 2) c.cap22_14_2 4 +
       2 * cappedMassQ (sectorMass14 c.D0 c.D1 c.a1 c.tLo c.tHi 22 tbl0_22 tbl1_22 c.sides22 3) c.cap22_14_3 4)
    have hres56 : sys.Z 56 22 - |lam22 0 i₀| ^ 56 ≤ (tail56Q : ℝ) := by
      simpa only [show 14 * 4 = 56 from rfl] using htail22 4 (by omega)
    have hZ56_pos : 0 < sys.Z 56 22 := sys.Z_pos ⟨28, by omega⟩ (by omega) (by norm_num)
    have hZ112_ge_dom : |lam22 0 i₀| ^ 112 ≤ sys.Z 112 22 := by
      rw [hZ22_even 112 ⟨56, by omega⟩ (by omega)]
      have h0 : |lam22 0 i₀| ^ 112 ≤ ∑' i, lam22 0 i ^ 112 := by
        have hrew : ∀ i, lam22 0 i ^ 112 = |lam22 0 i| ^ 112 := fun i => by
          rw [show (112 : ℕ) = 14 * 8 by rfl, pow_mul, hpow14, ← pow_mul]
        simp_rw [hrew]
        exact (hsumm22 0 112 (by omega)).le_tsum i₀ (fun k _ => pow_nonneg (abs_nonneg _) 112)
      have hnn : ∀ sec : Fin 4, 0 ≤ ∑' i, lam22 sec i ^ 112 := fun sec => by
        have hrew : ∀ i, lam22 sec i ^ 112 = |lam22 sec i| ^ 112 := fun i => by
          rw [show (112 : ℕ) = 14 * 8 by rfl, pow_mul, hpow14, ← pow_mul]
        simp_rw [hrew]; exact tsum_nonneg fun k => pow_nonneg (abs_nonneg _) 112
      linarith only [h0, hnn 1, hnn 2, hnn 3]
    have hlo14_pos : 0 < (c.lo22_14_lo : ℝ) := by exact_mod_cast hlo22lo_pos
    have hlo56_pos : 0 < (c.lo22_14_lo : ℝ) ^ 4 := pow_pos hlo14_pos 4
    have hdom56_ge : (c.lo22_14_lo : ℝ) ^ 4 ≤ |lam22 0 i₀| ^ 56 := by
      rw [show (56 : ℕ) = 14 * 4 by rfl, pow_mul]
      have h14 : (c.lo22_14_lo : ℝ) ≤ |lam22 0 i₀| ^ 14 :=
        le_trans (by exact_mod_cast hlo22_lo_le) (pow_le_pow_left₀ (by exact_mod_cast hlo22_pos.le) hi₀.le 14)
      exact pow_le_pow_left₀ hlo14_pos.le h14 4
    have hZ112_ge_dom2 : (|lam22 0 i₀| ^ 56) ^ 2 ≤ sys.Z 112 22 := by
      simpa only [← pow_mul, show 56 * 2 = 112 from rfl] using hZ112_ge_dom
    have hp_rat : (1 : ℝ) - (1 + (tail56Q : ℝ) / (c.lo22_14_lo : ℝ) ^ 4)⁻¹ ^ 2 ≤ (c.p0 : ℝ) := by
      have hp : ((1 - (1 + tail56Q / c.lo22_14_lo ^ 4)⁻¹ ^ 2 : ℚ) : ℝ) ≤ (c.p0 : ℝ) := by exact_mod_cast hp0_le
      push_cast at hp; exact hp
    have hSeq : sys.toPuritySystem1D.S 56 22 = sys.Z 112 22 / (sys.Z 56 22) ^ 2 := rfl
    rw [hSeq]
    exact purity_of_dom_tail hZ56_pos hlo56_pos hdom56_ge (by exact_mod_cast htail22_nn) hres56 hZ112_ge_dom2 hp_rat
  exact ⟨hS56, hT112⟩

/-- **PURE-KERNEL VARIATIONAL SUB-CHORD GAP THEOREM (`b = (14, 22)`, `L ≥ 896`)**:
plugs directly into `MPSCerts.Chord_XX.variational_bound` (zero external variational oracle!). -/
theorem subchord_gap_896_of_var
    (tbl0_14 tbl1_14 tbl0_22 tbl1_22 : AnchorTable) (c : SubChordCert)
    (hcheck : checkSubChordD4 tbl0_14 tbl1_14 tbl0_22 tbl1_22 c = true)
    (hE0_14 : AnchorEnclosed c.D0 (c.a0 + c.a1 * c.D0) 14 tbl0_14)
    (hE1_14 : AnchorEnclosed c.D1 (c.a0 + c.a1 * c.D1) 14 tbl1_14)
    (hE0_22 : AnchorEnclosed c.D0 (c.a0 + c.a1 * c.D0) 22 tbl0_22)
    (hE1_22 : AnchorEnclosed c.D1 (c.a0 + c.a1 * c.D1) 22 tbl1_22)
    (hvar : ∀ (n_t : ℕ) (hnt : n_t = 112) (D' : ℝ), (c.D0 : ℝ) ≤ D' → D' ≤ (c.D1 : ℝ) →
      ∃ ψ : Spin1Cfg n_t → ℝ, 0 < dotProduct ψ ψ ∧
        dotProduct ψ ((H_spin1 n_t (by omega) D' rotI).mulVec ψ) +
          (((c.a0 : ℝ) + (c.a1 : ℝ) * D') * (n_t : ℝ)) * dotProduct ψ ψ ≤ 0) :
    ∀ D : ℝ, ((c.D0 + c.tLo * (c.D1 - c.D0) : ℚ) : ℝ) ≤ D →
             D ≤ ((c.D0 + c.tHi * (c.D1 - c.D0) : ℚ) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : 896 ≤ L,
        ∃ k₀ : Spin1Cfg L,
          (∀ k : Spin1Cfg L,
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
          (∀ k : Spin1Cfg L, k ≠ k₀ →
            Real.log 20 / 352 <
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
                (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀) := by
  unfold checkSubChordD4 at hcheck
  simp only [Bool.and_eq_true] at hcheck
  intro D hDlo hDhi L hL_even hL_ge
  let sys := spin1SpectralSystem D ((c.a0 : ℝ) + (c.a1 : ℝ) * D)
  have hinit := subchord_init_purities tbl0_14 tbl1_14 tbl0_22 tbl1_22 c hcheck.1
    hE0_14 hE1_14 hE0_22 hE1_22 hvar D hDlo hDhi
  have h896 := four_rounds_of_checkSubBoot4 sys.toPuritySystem1D c hcheck.2 hinit.1 hinit.2
  have hG5 : bootstrapCoeff (1 / 100 : ℝ) ≤ 5 := by unfold bootstrapCoeff; norm_num
  have hd_pos : 0 < sys.d L := sys.d_pos L hL_even (by omega)
  rcases Finset.exists_min_image Finset.univ (sys.E L) ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ with ⟨k₀, _, hk₀_min⟩
  have hres := uniform_gap_from_purities sys.toPuritySystem1D sys.interp
    (n₀ := 896) (b₀ := 352) (u₀ := 1 / 100) (C := 5)
    ⟨448, by omega⟩ (by omega) (by norm_num)
    (by norm_num) (by norm_num) hG5 (by norm_num) (by norm_num)
    h896.1 (by convert h896.2 using 2) hL_even hL_ge
    (fun k => sys.E L k + sys.a * (L : ℝ)) k₀
    (fun k => by linarith only [hk₀_min k (Finset.mem_univ k)])
    (fun bR hbR => sys.Z_eq L bR hL_even (by omega) hbR)
  have h20 : (1 : ℝ) / (5 * (1 / 100 : ℝ)) = 20 := by norm_num
  let e := Fintype.equivFin (Spin1Cfg L)
  refine ⟨e.symm k₀, fun k => ?_, fun k hne => ?_⟩
  · have h := hk₀_min (e k) (Finset.mem_univ _)
    simpa [sys, spin1SpectralSystem, e, show 3 ≤ L by omega] using h
  · have hne' : e k ≠ k₀ := fun heq => hne (by simpa [e] using congrArg e.symm heq)
    have h := hres.2 (e k) hne'
    rw [h20] at h
    have h' : Real.log 20 / 352 < sys.E L (e k) - sys.E L k₀ := by linarith only [h]
    simpa [sys, spin1SpectralSystem, e, show 3 ≤ L by omega] using h'

/-- **PURE-KERNEL VARIATIONAL 5-ROUND SUB-CHORD GAP THEOREM (`b = (14, 22)`, `L ≥ 1792`)**:
plugs directly into `MPSCerts.Chord_XX.variational_bound` (zero external variational oracle!). -/
theorem subchord_gap_1792_of_var
    (tbl0_14 tbl1_14 tbl0_22 tbl1_22 : AnchorTable) (c : SubChordCert) (p5 q5 : ℚ)
    (hcheck : checkSubChordD4_5 tbl0_14 tbl1_14 tbl0_22 tbl1_22 c p5 q5 = true)
    (hE0_14 : AnchorEnclosed c.D0 (c.a0 + c.a1 * c.D0) 14 tbl0_14)
    (hE1_14 : AnchorEnclosed c.D1 (c.a0 + c.a1 * c.D1) 14 tbl1_14)
    (hE0_22 : AnchorEnclosed c.D0 (c.a0 + c.a1 * c.D0) 22 tbl0_22)
    (hE1_22 : AnchorEnclosed c.D1 (c.a0 + c.a1 * c.D1) 22 tbl1_22)
    (hvar : ∀ (n_t : ℕ) (hnt : n_t = 112) (D' : ℝ), (c.D0 : ℝ) ≤ D' → D' ≤ (c.D1 : ℝ) →
      ∃ ψ : Spin1Cfg n_t → ℝ, 0 < dotProduct ψ ψ ∧
        dotProduct ψ ((H_spin1 n_t (by omega) D' rotI).mulVec ψ) +
          (((c.a0 : ℝ) + (c.a1 : ℝ) * D') * (n_t : ℝ)) * dotProduct ψ ψ ≤ 0) :
    ∀ D : ℝ, ((c.D0 + c.tLo * (c.D1 - c.D0) : ℚ) : ℝ) ≤ D →
             D ≤ ((c.D0 + c.tHi * (c.D1 - c.D0) : ℚ) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : 1792 ≤ L,
        ∃ k₀ : Spin1Cfg L,
          (∀ k : Spin1Cfg L,
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
          (∀ k : Spin1Cfg L, k ≠ k₀ →
            Real.log 20 / 704 <
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
                (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀) := by
  unfold checkSubChordD4_5 at hcheck
  simp only [Bool.and_eq_true] at hcheck
  intro D hDlo hDhi L hL_even hL_ge
  let sys := spin1SpectralSystem D ((c.a0 : ℝ) + (c.a1 : ℝ) * D)
  have hinit := subchord_init_purities tbl0_14 tbl1_14 tbl0_22 tbl1_22 c hcheck.1
    hE0_14 hE1_14 hE0_22 hE1_22 hvar D hDlo hDhi
  have h1792 := five_rounds_of_checkSubBoot5 sys.toPuritySystem1D c p5 q5 hcheck.2 hinit.1 hinit.2
  have hG5 : bootstrapCoeff (1 / 100 : ℝ) ≤ 5 := by unfold bootstrapCoeff; norm_num
  have hd_pos : 0 < sys.d L := sys.d_pos L hL_even (by omega)
  rcases Finset.exists_min_image Finset.univ (sys.E L) ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ with ⟨k₀, _, hk₀_min⟩
  have hres := uniform_gap_from_purities sys.toPuritySystem1D sys.interp
    (n₀ := 1792) (b₀ := 704) (u₀ := 1 / 100) (C := 5)
    ⟨896, by omega⟩ (by omega) (by norm_num)
    (by norm_num) (by norm_num) hG5 (by norm_num) (by norm_num)
    h1792.1 (by convert h1792.2 using 2) hL_even hL_ge
    (fun k => sys.E L k + sys.a * (L : ℝ)) k₀
    (fun k => by linarith only [hk₀_min k (Finset.mem_univ k)])
    (fun bR hbR => sys.Z_eq L bR hL_even (by omega) hbR)
  have h20 : (1 : ℝ) / (5 * (1 / 100 : ℝ)) = 20 := by norm_num
  let e := Fintype.equivFin (Spin1Cfg L)
  refine ⟨e.symm k₀, fun k => ?_, fun k hne => ?_⟩
  · have h := hk₀_min (e k) (Finset.mem_univ _)
    simpa [sys, spin1SpectralSystem, e, show 3 ≤ L by omega] using h
  · have hne' : e k ≠ k₀ := fun heq => hne (by simpa [e] using congrArg e.symm heq)
    have h := hres.2 (e k) hne'
    rw [h20] at h
    have h' : Real.log 20 / 704 < sys.E L (e k) - sys.E L k₀ := by linarith only [h]
    simpa [sys, spin1SpectralSystem, e, show 3 ≤ L by omega] using h'

/-- Endpoint-witness wrapper kept for `Pilot2Chord` backwards compatibility. -/
theorem subchord_physical_spin1_gap_896
    (tbl0_14 tbl1_14 tbl0_22 tbl1_22 : AnchorTable) (c : SubChordCert)
    (hcheck : checkSubChordD4 tbl0_14 tbl1_14 tbl0_22 tbl1_22 c = true)
    (hE0_14 : AnchorEnclosed c.D0 (c.a0 + c.a1 * c.D0) 14 tbl0_14)
    (hE1_14 : AnchorEnclosed c.D1 (c.a0 + c.a1 * c.D1) 14 tbl1_14)
    (hE0_22 : AnchorEnclosed c.D0 (c.a0 + c.a1 * c.D0) 22 tbl0_22)
    (hE1_22 : AnchorEnclosed c.D1 (c.a0 + c.a1 * c.D1) 22 tbl1_22)
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_D0 : dotProduct ψ (H_spin1_shifted n_trial (by omega) (c.D0 : ℝ) ((c.a0 : ℝ) + (c.a1 : ℝ) * (c.D0 : ℝ)) rotI *ᵥ ψ) ≤ 0)
    (hψ_D1 : dotProduct ψ (H_spin1_shifted n_trial (by omega) (c.D1 : ℝ) ((c.a0 : ℝ) + (c.a1 : ℝ) * (c.D1 : ℝ)) rotI *ᵥ ψ) ≤ 0) :
    ∀ D : ℝ, ((c.D0 + c.tLo * (c.D1 - c.D0) : ℚ) : ℝ) ≤ D →
             D ≤ ((c.D0 + c.tHi * (c.D1 - c.D0) : ℚ) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : 896 ≤ L,
        ∃ k₀ : Spin1Cfg L,
          (∀ k : Spin1Cfg L,
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
          (∀ k : Spin1Cfg L, k ≠ k₀ →
            Real.log 20 / 352 <
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
                (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀) := by
  have hvar : ∀ (n_t : ℕ) (hnt : n_t = 112) (D' : ℝ), (c.D0 : ℝ) ≤ D' → D' ≤ (c.D1 : ℝ) →
      ∃ ψ' : Spin1Cfg n_t → ℝ, 0 < dotProduct ψ' ψ' ∧
        dotProduct ψ' ((H_spin1 n_t (by omega) D' rotI).mulVec ψ') +
          (((c.a0 : ℝ) + (c.a1 : ℝ) * D') * (n_t : ℝ)) * dotProduct ψ' ψ' ≤ 0 := by
    intro n_t hnt D' h0 h1
    have hD01 : (c.D0 : ℝ) ≤ (c.D1 : ℝ) := le_trans h0 h1
    have hD := rayleigh_interp_of_endpoints (by omega) (c.a0 : ℝ) (c.a1 : ℝ) (c.D0 : ℝ) (c.D1 : ℝ)
      hD01 rotI ψ hψ_D0 hψ_D1 h0 h1
    have hnt_eq : n_trial = n_t := hn_trial.trans hnt.symm
    subst hnt_eq
    refine ⟨ψ, hψ_nz, ?_⟩
    have heq : dotProduct ψ (H_spin1_shifted n_trial (by omega) D' ((c.a0 : ℝ) + (c.a1 : ℝ) * D') rotI *ᵥ ψ) =
        dotProduct ψ ((H_spin1 n_trial (by omega) D' rotI).mulVec ψ) +
          (((c.a0 : ℝ) + (c.a1 : ℝ) * D') * (n_trial : ℝ)) * dotProduct ψ ψ := by
      unfold H_spin1_shifted
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith only [hD, heq]
  exact subchord_gap_896_of_var tbl0_14 tbl1_14 tbl0_22 tbl1_22 c hcheck hE0_14 hE1_14 hE0_22 hE1_22 hvar

/-- Endpoint-witness 5-round wrapper (`L ≥ 1792`). -/
theorem subchord_physical_spin1_gap_1792
    (tbl0_14 tbl1_14 tbl0_22 tbl1_22 : AnchorTable) (c : SubChordCert) (p5 q5 : ℚ)
    (hcheck : checkSubChordD4_5 tbl0_14 tbl1_14 tbl0_22 tbl1_22 c p5 q5 = true)
    (hE0_14 : AnchorEnclosed c.D0 (c.a0 + c.a1 * c.D0) 14 tbl0_14)
    (hE1_14 : AnchorEnclosed c.D1 (c.a0 + c.a1 * c.D1) 14 tbl1_14)
    (hE0_22 : AnchorEnclosed c.D0 (c.a0 + c.a1 * c.D0) 22 tbl0_22)
    (hE1_22 : AnchorEnclosed c.D1 (c.a0 + c.a1 * c.D1) 22 tbl1_22)
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_D0 : dotProduct ψ (H_spin1_shifted n_trial (by omega) (c.D0 : ℝ) ((c.a0 : ℝ) + (c.a1 : ℝ) * (c.D0 : ℝ)) rotI *ᵥ ψ) ≤ 0)
    (hψ_D1 : dotProduct ψ (H_spin1_shifted n_trial (by omega) (c.D1 : ℝ) ((c.a0 : ℝ) + (c.a1 : ℝ) * (c.D1 : ℝ)) rotI *ᵥ ψ) ≤ 0) :
    ∀ D : ℝ, ((c.D0 + c.tLo * (c.D1 - c.D0) : ℚ) : ℝ) ≤ D →
             D ≤ ((c.D0 + c.tHi * (c.D1 - c.D0) : ℚ) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : 1792 ≤ L,
        ∃ k₀ : Spin1Cfg L,
          (∀ k : Spin1Cfg L,
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
          (∀ k : Spin1Cfg L, k ≠ k₀ →
            Real.log 20 / 704 <
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
                (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀) := by
  have hvar : ∀ (n_t : ℕ) (hnt : n_t = 112) (D' : ℝ), (c.D0 : ℝ) ≤ D' → D' ≤ (c.D1 : ℝ) →
      ∃ ψ' : Spin1Cfg n_t → ℝ, 0 < dotProduct ψ' ψ' ∧
        dotProduct ψ' ((H_spin1 n_t (by omega) D' rotI).mulVec ψ') +
          (((c.a0 : ℝ) + (c.a1 : ℝ) * D') * (n_t : ℝ)) * dotProduct ψ' ψ' ≤ 0 := by
    intro n_t hnt D' h0 h1
    have hD01 : (c.D0 : ℝ) ≤ (c.D1 : ℝ) := le_trans h0 h1
    have hD := rayleigh_interp_of_endpoints (by omega) (c.a0 : ℝ) (c.a1 : ℝ) (c.D0 : ℝ) (c.D1 : ℝ)
      hD01 rotI ψ hψ_D0 hψ_D1 h0 h1
    have hnt_eq : n_trial = n_t := hn_trial.trans hnt.symm
    subst hnt_eq
    refine ⟨ψ, hψ_nz, ?_⟩
    have heq : dotProduct ψ (H_spin1_shifted n_trial (by omega) D' ((c.a0 : ℝ) + (c.a1 : ℝ) * D') rotI *ᵥ ψ) =
        dotProduct ψ ((H_spin1 n_trial (by omega) D' rotI).mulVec ψ) +
          (((c.a0 : ℝ) + (c.a1 : ℝ) * D') * (n_trial : ℝ)) * dotProduct ψ ψ := by
      unfold H_spin1_shifted
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith only [hD, heq]
  exact subchord_gap_1792_of_var tbl0_14 tbl1_14 tbl0_22 tbl1_22 c p5 q5 hcheck hE0_14 hE1_14 hE0_22 hE1_22 hvar

/-- Monotonicity downgrade from `(896, log 20 / 352)` to `(1792, log 20 / 704)` for band stitching. -/
theorem gap_896_to_1792 {D : ℝ} {L : ℕ} (hL_ge : 1792 ≤ L)
    (h896 : ∃ k₀ : Spin1Cfg L,
      (∀ k : Spin1Cfg L,
        (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
          (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
      (∀ k : Spin1Cfg L, k ≠ k₀ →
        Real.log 20 / 352 <
          (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀)) :
    ∃ k₀ : Spin1Cfg L,
      (∀ k : Spin1Cfg L,
        (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
          (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
      (∀ k : Spin1Cfg L, k ≠ k₀ →
        Real.log 20 / 704 <
          (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀) := by
  rcases h896 with ⟨k₀, hmin, hgap⟩
  refine ⟨k₀, hmin, fun k hne => ?_⟩
  have hlog : 0 < Real.log 20 := Real.log_pos (by norm_num)
  have hlt : Real.log 20 / 704 < Real.log 20 / 352 := by linarith
  exact hlt.trans (hgap k hne)

/-- Generic `charpoly.roots` reformulation of an `IsHermitian.eigenvalues` uniform spectral gap. -/
theorem charpoly_gap_of_eig_gap {L : ℕ} (hL3 : 3 ≤ L) {D γ : ℝ}
    (h : ∃ k₀ : Spin1Cfg L,
      (∀ k : Spin1Cfg L,
        (H_spin1_isHermitian L hL3 D rotI).eigenvalues k₀ ≤
          (H_spin1_isHermitian L hL3 D rotI).eigenvalues k) ∧
      (∀ k : Spin1Cfg L, k ≠ k₀ →
        γ <
          (H_spin1_isHermitian L hL3 D rotI).eigenvalues k -
            (H_spin1_isHermitian L hL3 D rotI).eigenvalues k₀)) :
    ∃ (E₀ : ℝ) (rest : Multiset ℝ),
      (H_spin1 L hL3 D rotI).charpoly.roots = E₀ ::ₘ rest ∧
      rest.card + 1 = 3 ^ L ∧
      ∀ E ∈ rest, γ < E - E₀ := by
  rcases h with ⟨k₀, _, hsep⟩
  let hH := H_spin1_isHermitian L hL3 D rotI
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

end HaldaneMacroBand.D4IntervalFilter
