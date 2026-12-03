import HaldaneMacroBand.MPSBlockCheckers
import Mathlib.Tactic

/-!
# Continuous-Chord Pure-Kernel `W`-Symmetric MPS Certificate Checker (`MPSChordCert`)

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
Date: 2 December 2026

Extends `MPSBlockCheckers` to **continuous anisotropy chords `D ∈ [D0, D1]`** using a single
fixed integer `W`-symmetric `U(1) × ⟨Σ, G_S⟩` MPS tensor `A`:
1. Proves the exact affine trace identity for `B_shifted A D a`:
   for any `D ∈ [D0, D1]` and linear shift `a(D) = a_intercept + a_slope * D`,
   `Tr(B_shifted A D (a(D)) * (T_mps A)^(L-2))` is a convex combination of the two endpoint
   traces at `(D0, a(D0))` and `(D1, a(D1))`.
2. Checks the `T_mps A` symmetry-block spectral bound **ONCE** per chord (`r_neg = 0` for
   chords across `[-0.100, +0.250]`, or optional `r_neg = 1` deflating the single `K4+-`
   mode for the far-negative wing `[-0.150, -0.100]`), allowing each undeflated block to use
   either fast `O(d^2)` `PosVecBlockCert` or signed `O(d^3)` `CholBlockCert`.
3. Checks the `B_shifted` Rayleigh / perturbation / envelope inequalities at BOTH endpoints
   `(D0, a_D0)` and `(D1, a_D1)`, discharging for **every real `D ∈ [D0, D1]`** and **every
   even `L ≥ L₀`** a concrete real Cartesian variational witness `ψ : Spin1Cfg L → ℝ` on
   `H_spin1 L _ D rotI` with `0 < ψ ⬝ᵥ ψ` and `ψ ⬝ᵥ H_spin1 ψ + ((a_intercept + a_slope * D) * L) * (ψ ⬝ᵥ ψ) ≤ 0`.
-/

namespace HaldaneMacroBand.MPSChordCert

open scoped BigOperators Matrix Kronecker
open Matrix PurityBootstrap.Spin1Hamiltonian HaldaneMacroBand.Spin1MPS
  HaldaneMacroBand.MPSCheckers HaldaneMacroBand.MPSBlockCheckers

/-! ## Section 1: Convex Interpolation of Periodic MPS Energy Trace Across `[D0, D1]` -/

/-- Exact convex combination identity for `B_shifted` at a fixed MPS tensor `A`. -/
lemma B_shifted_convex_combo {χ : ℕ} (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ)
    (D0 D1 a0 a1 t : ℝ) :
    B_shifted A ((1 - t) * D0 + t * D1) ((1 - t) * a0 + t * a1) =
      (1 - t) • B_shifted A D0 a0 + t • B_shifted A D1 a1 := by
  ext p q
  simp only [B_shifted, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- If a fixed MPS tensor `A` satisfies `0 < Tr(T^L)` and `Tr(B_shifted A D_k a_k * T^{L-2}) ≤ 0`
at both endpoints `k = 0, 1`, then for EVERY `D ∈ [D0, D1]` with linear shift `a(D) = a_int + a_sl * D`
matching `a0, a1` at `D0, D1`, there exists a nonzero real Cartesian witness `ψ` on `H_spin1 L _ D rotI`! -/
theorem exists_real_cart_rayleigh_of_mps_two_endpoints
    {χ L : ℕ} (hL3 : 3 ≤ L) (A : Fin 3 → Matrix (Fin χ) (Fin χ) ℝ)
    {D0 D1 a0 a1 a_int a_sl : ℝ}
    (hD01 : D0 < D1)
    (ha0 : a_int + a_sl * D0 = a0)
    (ha1 : a_int + a_sl * D1 = a1)
    (hnorm : 0 < Matrix.trace ((T_mps A) ^ L))
    (hE0 : Matrix.trace (B_shifted A D0 a0 * (T_mps A) ^ (L - 2)) ≤ 0)
    (hE1 : Matrix.trace (B_shifted A D1 a1 * (T_mps A) ^ (L - 2)) ≤ 0) :
    ∀ D : ℝ, D0 ≤ D → D ≤ D1 →
      ∃ ψ : Spin1Cfg L → ℝ, 0 < dotProduct ψ ψ ∧
        dotProduct ψ ((H_spin1 L hL3 D rotI).mulVec ψ) +
          ((a_int + a_sl * D) * (L : ℝ)) * dotProduct ψ ψ ≤ 0 := by
  intro D hD0 hD1
  let t : ℝ := (D - D0) / (D1 - D0)
  have hden : 0 < D1 - D0 := sub_pos.mpr hD01
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hD0) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hD1 D0)
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hD_eq : (1 - t) * D0 + t * D1 = D := by
    dsimp only [t]; field_simp [hden.ne']; ring
  have ha_eq : (1 - t) * a0 + t * a1 = a_int + a_sl * D := by
    rw [← ha0, ← ha1]; dsimp only [t]; field_simp [hden.ne']; ring
  have hED : Matrix.trace (B_shifted A D (a_int + a_sl * D) * (T_mps A) ^ (L - 2)) ≤ 0 := by
    rw [← ha_eq, ← hD_eq, B_shifted_convex_combo, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    nlinarith
  exact exists_real_cart_rayleigh_of_mps_trace hL3 A D (a_int + a_sl * D) hnorm hED

/-! ## Section 2: Flexible Undeflated Block Certificate (`PosVec` or Signed `Chol`) -/

/-- Either an `O(d^2)` weighted positive-vector certificate or an undeflated `O(d^3)` Cholesky pair. -/
inductive UndeflBlockCert where
  | pos (p : PosVecBlockCert)
  | chol (c : CholBlockCert)

def jPredC (g : WSymmGeom) (dh τ : ℤ) (p : ℕ × ℕ) : Bool :=
  decide (get1 g.h_arr p.1 - get1 g.h_arr p.2 == dh) &&
  decide (jPair g p != p || τ * pairSgnInt g p == 1)

def rawPredC (g : WSymmGeom) (p : ℕ × ℕ) : Bool :=
  decide (3 ≤ get1 g.h_arr p.1 - get1 g.h_arr p.2)

/-- Check an undeflated `K4` block (`Δ = 0, (τS, τG)`). -/
def checkK4UndeflBlock (g : WSymmGeom) (τS τG q_num q_den : ℤ) (b : UndeflBlockCert) : Bool :=
  let orbFn := k4OrbitList g τS τG
  match b with
  | .pos p =>
      checkOrbitCoverage g.χ (k4Pred g τS τG) orbFn p.reps &&
      checkPosVecFn p.reps.size (orbM g orbFn p.reps) (orbW g orbFn p.reps) p.u_vec q_num q_den
  | .chol c =>
      checkOrbitCoverage g.χ (k4Pred g τS τG) orbFn c.reps &&
      checkBlockCholPair c.reps.size (orbW g orbFn c.reps) (orbM g orbFn c.reps)
        false #[] 0 1 q_num q_den c.sc_p_num c.sc_p_den c.sc_m_num c.sc_m_den c.L_p c.L_m

/-- Check an undeflated `J` block (`Δ = 2 * dh, τJ`). -/
def checkJUndeflBlock (g : WSymmGeom) (dh τJ q_num q_den : ℤ) (b : UndeflBlockCert) : Bool :=
  let orbFn := jOrbitList g τJ
  match b with
  | .pos p =>
      checkOrbitCoverage g.χ (jPredC g dh τJ) orbFn p.reps &&
      checkPosVecFn p.reps.size (orbM g orbFn p.reps) (orbW g orbFn p.reps) p.u_vec q_num q_den
  | .chol c =>
      checkOrbitCoverage g.χ (jPredC g dh τJ) orbFn c.reps &&
      checkBlockCholPair c.reps.size (orbW g orbFn c.reps) (orbM g orbFn c.reps)
        false #[] 0 1 q_num q_den c.sc_p_num c.sc_p_den c.sc_m_num c.sc_m_den c.L_p c.L_m

lemma k4_undefl_bound {g : WSymmGeom} (P : WSymmGeomProps g) {τS τG q_num q_den : ℤ}
    {b : UndeflBlockCert} (hτS : τS = 1 ∨ τS = -1) (hτG : τG = 1 ∨ τG = -1)
    (hchk : checkK4UndeflBlock g τS τG q_num q_den b = true) :
    let S := simOfW (fun p => P.w p.1 * P.w p.2) (T_mps (matAOfArr g.χ g.A))
    ∀ x : Fin g.χ × Fin g.χ → ℝ,
      (∀ p, P.h p.1 ≠ P.h p.2 → x p = 0) →
      (∀ p, x (p.2, p.1) = (τS : ℝ) * x p) →
      (∀ p, x (P.flip p.1, P.flip p.2) = (τG : ℝ) * (P.sgn p.1 * P.sgn p.2) * x p) →
      |dotProduct x (S.mulVec x)| ≤ ((q_num : ℝ) / (q_den : ℝ)) * dotProduct x x := by
  intro S x hxs hxS hxG
  cases b with
  | pos p =>
    simp only [checkK4UndeflBlock, Bool.and_eq_true] at hchk
    have hblk := k4Block_quad_eq P hτS hτG hchk.1
    have hx := hblk.2 x hxs hxS hxG
    rw [hx.1, hx.2.1]
    exact quad_le_of_checkPosVecFn hchk.2 _ hblk.1 (fun _ _ => rfl) _
  | chol c =>
    simp only [checkK4UndeflBlock, Bool.and_eq_true] at hchk
    have hblk := k4Block_quad_eq P hτS hτG hchk.1
    have hx := hblk.2 x hxs hxS hxG
    rw [hx.1, hx.2.1]
    have hq := quad_le_of_checkBlockCholPair hchk.2 _ hblk.1 (fun _ _ => rfl)
      (fun a : Fin c.reps.size => let pa := getRep c.reps a.1
        if h : pa.1 < g.χ ∧ pa.2 < g.χ then
          x (⟨pa.1, h.1⟩, ⟨pa.2, h.2⟩) / Real.sqrt (P.w ⟨pa.1, h.1⟩ * P.w ⟨pa.2, h.2⟩) else 0)
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hq
    exact hq

lemma j_undefl_bound {g : WSymmGeom} (P : WSymmGeomProps g) {dh τJ q_num q_den : ℤ}
    {b : UndeflBlockCert} (hτJ : τJ = 1 ∨ τJ = -1)
    (hchk : checkJUndeflBlock g dh τJ q_num q_den b = true) :
    let S := simOfW (fun p => P.w p.1 * P.w p.2) (T_mps (matAOfArr g.χ g.A))
    ∀ x : Fin g.χ × Fin g.χ → ℝ,
      (∀ p, P.h p.1 - P.h p.2 ≠ dh → x p = 0) →
      (∀ p, x (P.flip p.2, P.flip p.1) = (τJ : ℝ) * (P.sgn p.1 * P.sgn p.2) * x p) →
      |dotProduct x (S.mulVec x)| ≤ ((q_num : ℝ) / (q_den : ℝ)) * dotProduct x x := by
  intro S x hxs hxJ
  cases b with
  | pos p =>
    simp only [checkJUndeflBlock, Bool.and_eq_true] at hchk
    have hblk := jBlock_quad_eq P (dh := dh) hτJ hchk.1
    have hx := hblk.2 x hxs hxJ
    rw [hx.1, hx.2.1]
    exact quad_le_of_checkPosVecFn hchk.2 _ hblk.1 (fun _ _ => rfl) _
  | chol c =>
    simp only [checkJUndeflBlock, Bool.and_eq_true] at hchk
    have hblk := jBlock_quad_eq P (dh := dh) hτJ hchk.1
    have hx := hblk.2 x hxs hxJ
    rw [hx.1, hx.2.1]
    have hq := quad_le_of_checkBlockCholPair hchk.2 _ hblk.1 (fun _ _ => rfl)
      (fun a : Fin c.reps.size => let pa := getRep c.reps a.1
        if h : pa.1 < g.χ ∧ pa.2 < g.χ then
          x (⟨pa.1, h.1⟩, ⟨pa.2, h.2⟩) / Real.sqrt (P.w ⟨pa.1, h.1⟩ * P.w ⟨pa.2, h.2⟩) else 0)
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hq
    exact hq

/-! ## Section 3: Endpoint `B_shifted` Data & Complete `r_neg = 0` Two-Endpoint Chord Certificate -/

/-- Endpoint-specific `B_shifted(A, D_k, a_k)` certificate data (shared `c_den` and `A`). -/
structure EndpointBCert where
  D_num : ℤ
  a_num : ℤ
  p_arr : Array ℤ
  m2n_arr : Array (Array ℤ)
  CB_num : ℤ
  CB_den : ℤ
  b0_num : ℤ
  b0_den : ℤ
  b0eff_num : ℤ
  b0eff_den : ℤ
  normBv0_num : ℤ
  normBv0_den : ℤ
  BV0 : Array (Array ℤ)

/-- Pure-integer two-endpoint `W`-symmetric symmetry-block MPS chord certificate (`r_neg = 0`):
checks `T_mps A` ONCE and `B_shifted` at BOTH `(D0, a0)` and `(D1, a1)`! -/
structure WSymmChordCert0 where
  geom : WSymmGeom
  L₀ : ℕ
  c_den : ℤ
  q_num : ℤ
  q_den : ℤ
  μ0_num : ℤ
  μ0_den : ℤ
  ε0_num : ℤ
  ε0_den : ℤ
  F2_num : ℤ
  F2_den : ℤ
  v0_blk : Array ℤ
  P_arr : Array (Array (Array (Array ℤ)))
  V0 : Array (Array ℤ)
  TV0 : Array (Array ℤ)
  -- Two endpoints (D0 < D1)
  ep0 : EndpointBCert
  ep1 : EndpointBCert
  -- 9 symmetry blocks: ONLY `0pp` deflated by `v0`; all 8 others undeflated!
  blk_0_pp  : CholBlockCert
  blk_0_pm  : UndeflBlockCert
  blk_0_mp  : UndeflBlockCert
  blk_0_mm  : UndeflBlockCert
  blk_2_p   : UndeflBlockCert
  blk_2_m   : UndeflBlockCert
  blk_4_p   : UndeflBlockCert
  blk_4_m   : UndeflBlockCert
  blk_6_raw : PosVecBlockCert

def checkEndpointHeader (ep : EndpointBCert) : Bool :=
  decide (0 < ep.b0_den) && decide (0 < ep.b0_num) &&
  decide (0 < ep.b0eff_den) && decide (0 < ep.b0eff_num) &&
  decide (0 < ep.normBv0_den) && decide (0 ≤ ep.normBv0_num)

def checkEndpointB (g : WSymmGeom) (P_arr : Array (Array (Array (Array ℤ))))
    (V0 : Array (Array ℤ)) (N0 : ℤ)
    (L₀ : ℕ) (c_den q_num q_den μ0_num μ0_den ε0_num ε0_den F2_num F2_den : ℤ)
    (ep : EndpointBCert) : Bool :=
  checkEndpointHeader ep &&
  checkCBFactorized g.χ g.A ep.D_num ep.a_num c_den ep.p_arr ep.m2n_arr ep.CB_num ep.CB_den &&
  checkEqArr2 g.χ ep.BV0 (applyBTransFromPEntry g.χ P_arr ep.D_num ep.a_num c_den V0) &&
  decide (ep.b0_den * wDot2 g.χ g.w_arr V0 ep.BV0 ≤ -(2 * c_den * ep.b0_num * N0)) &&
  decide (wDot2 g.χ g.w_arr ep.BV0 ep.BV0 * ep.normBv0_den * ep.normBv0_den ≤
    4 * c_den * c_den * N0 * ep.normBv0_num * ep.normBv0_num) &&
  let qQ : ℚ := (q_num : ℚ) / (q_den : ℚ)
  let μ0Q : ℚ := (μ0_num : ℚ) / (μ0_den : ℚ)
  let ε0Q : ℚ := (ε0_num : ℚ) / (ε0_den : ℚ)
  let b0Q : ℚ := (ep.b0_num : ℚ) / (ep.b0_den : ℚ)
  let b0eQ : ℚ := (ep.b0eff_num : ℚ) / (ep.b0eff_den : ℚ)
  let nBvQ : ℚ := (ep.normBv0_num : ℚ) / (ep.normBv0_den : ℚ)
  let CBQ : ℚ := (ep.CB_num : ℚ) / (ep.CB_den : ℚ)
  let F2Q : ℚ := (F2_num : ℚ) / (F2_den : ℚ)
  let δ0Q : ℚ := ε0Q / (μ0Q - qQ)
  decide (2 * δ0Q * nBvQ + δ0Q ^ 2 * (CBQ + b0Q) ≤ b0Q - b0eQ) &&
  decide (CBQ * F2Q * qQ ^ (L₀ - 4) ≤ b0eQ * μ0Q ^ (L₀ - 2))

def checkChord0Header (c : WSymmChordCert0) : Bool :=
  decide (4 ≤ c.L₀) &&
  decide (0 < c.c_den) && decide (c.ep0.D_num < c.ep1.D_num) &&
  decide (0 < c.q_den) && decide (0 < c.q_num) &&
  decide (0 < c.μ0_den) &&
  decide (0 < c.ε0_den) && decide (0 ≤ c.ε0_num) &&
  decide (0 < c.F2_den) && decide (0 ≤ c.F2_num) &&
  decide (c.q_num * c.μ0_den < c.μ0_num * c.q_den) &&
  decide (c.ε0_num * c.μ0_den * c.q_den < (c.μ0_num * c.q_den - c.q_num * c.μ0_den) * c.ε0_den) &&
  checkWSymmGeom c.geom

def checkChord0Core (c : WSymmChordCert0) : Bool :=
  let g := c.geom
  checkProdArr g.χ g.A c.P_arr &&
  checkEqArr2 g.χ c.V0 (expandOrbVec32Entry g (k4OrbitList g 1 1) c.blk_0_pp.reps c.v0_blk) &&
  checkEqArr2 g.χ c.TV0 (applyTTransEntry g.χ g.A c.V0) &&
  forceInt (wDot2 g.χ g.w_arr c.V0 c.V0) fun N0 =>
    decide (0 < N0) &&
    checkVecSymmK4 g 1 1 c.V0 &&
    decide (c.μ0_num * N0 ≤ c.μ0_den * wDot2 g.χ g.w_arr c.V0 c.TV0) &&
    decide (wResSq2 g.χ g.w_arr c.TV0 c.V0 c.μ0_num c.μ0_den * c.ε0_den * c.ε0_den ≤
      N0 * c.μ0_den * c.μ0_den * c.ε0_num * c.ε0_num) &&
    (let μ0Q : ℚ := (c.μ0_num : ℚ) / (c.μ0_den : ℚ)
     let F2Q : ℚ := (c.F2_num : ℚ) / (c.F2_den : ℚ)
     decide ((traceT2Int g.χ g.A : ℚ) - μ0Q ^ 2 ≤ F2Q)) &&
    checkEndpointB g c.P_arr c.V0 N0 c.L₀ c.c_den c.q_num c.q_den c.μ0_num c.μ0_den c.ε0_num c.ε0_den c.F2_num c.F2_den c.ep0 &&
    checkEndpointB g c.P_arr c.V0 N0 c.L₀ c.c_den c.q_num c.q_den c.μ0_num c.μ0_den c.ε0_num c.ε0_den c.F2_num c.F2_den c.ep1

def checkChord0Blocks (c : WSymmChordCert0) : Bool :=
  let g := c.geom
  (checkOrbitCoverage g.χ (k4Pred g 1 1) (k4OrbitList g 1 1) c.blk_0_pp.reps &&
   checkBlockCholPair c.blk_0_pp.reps.size
     (orbW g (k4OrbitList g 1 1) c.blk_0_pp.reps) (orbM g (k4OrbitList g 1 1) c.blk_0_pp.reps)
     true c.v0_blk c.μ0_num c.μ0_den c.q_num c.q_den
     c.blk_0_pp.sc_p_num c.blk_0_pp.sc_p_den c.blk_0_pp.sc_m_num c.blk_0_pp.sc_m_den
     c.blk_0_pp.L_p c.blk_0_pp.L_m) &&
  checkK4UndeflBlock g 1 (-1) c.q_num c.q_den c.blk_0_pm &&
  checkK4UndeflBlock g (-1) 1 c.q_num c.q_den c.blk_0_mp &&
  checkK4UndeflBlock g (-1) (-1) c.q_num c.q_den c.blk_0_mm &&
  checkJUndeflBlock g 1 1 c.q_num c.q_den c.blk_2_p &&
  checkJUndeflBlock g 1 (-1) c.q_num c.q_den c.blk_2_m &&
  checkJUndeflBlock g 2 1 c.q_num c.q_den c.blk_4_p &&
  checkJUndeflBlock g 2 (-1) c.q_num c.q_den c.blk_4_m &&
  (checkOrbitCoverage g.χ (rawPredC g) (fun p => [(p, 1, false)]) c.blk_6_raw.reps &&
   checkPosVecFn c.blk_6_raw.reps.size
     (orbM g (fun p => [(p, 1, false)]) c.blk_6_raw.reps)
     (orbW g (fun p => [(p, 1, false)]) c.blk_6_raw.reps)
     c.blk_6_raw.u_vec c.q_num c.q_den)

def checkWSymmChordCert0 (c : WSymmChordCert0) : Bool :=
  checkChord0Header c && checkChord0Core c && checkChord0Blocks c

lemma checkWSymmChordCert0_L0_ge_4 {c : WSymmChordCert0} (h : checkWSymmChordCert0 c = true) :
    4 ≤ c.L₀ := by
  unfold checkWSymmChordCert0 checkChord0Header at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  tauto

set_option maxHeartbeats 1200000 in
/-- Soundness of `checkChord0Blocks`: proves rank-1 (`v0`-only) deflated bound `‖S - μ0 v0 v0ᵀ‖ ≤ q`. -/
lemma checkChord0Blocks_bound (c : WSymmChordCert0) (P : WSymmGeomProps c.geom)
    (hblks : checkChord0Blocks c = true)
    (hV0_eq : vecOfMat2 c.geom.χ c.V0 =
      vecOfMat2 c.geom.χ (expandOrbVec32 c.geom (k4OrbitList c.geom 1 1) c.blk_0_pp.reps c.v0_blk))
    (hN0_pos : 0 < wDot2 c.geom.χ c.geom.w_arr c.V0 c.V0)
    (hv0_symm : checkVecSymmK4 c.geom 1 1 c.V0 = true)
    (hv0_supp : ∀ p : Fin c.geom.χ × Fin c.geom.χ, P.h p.1 ≠ P.h p.2 →
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 c.geom.χ c.V0 p /
        Real.sqrt (wDot2 c.geom.χ c.geom.w_arr c.V0 c.V0 : ℝ) = 0) :
    let g := c.geom
    let S := simOfW (fun p => P.w p.1 * P.w p.2) (T_mps (matAOfArr g.χ g.A))
    let v0_u : Fin g.χ × Fin g.χ → ℝ := fun p =>
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ c.V0 p / Real.sqrt (wDot2 g.χ g.w_arr c.V0 c.V0 : ℝ)
    ∀ x : Fin g.χ × Fin g.χ → ℝ,
      |dotProduct x (S.mulVec x) - ((c.μ0_num : ℝ) / (c.μ0_den : ℝ)) * (dotProduct v0_u x) ^ 2| ≤
        ((c.q_num : ℝ) / (c.q_den : ℝ)) * dotProduct x x := by
  intro g S v0_u x
  unfold checkChord0Blocks at hblks
  simp only [Bool.and_eq_true] at hblks
  rcases hblks with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcov_0pp, hchol_0pp⟩, h0pm⟩, h0mp⟩, h0mm⟩, h2p⟩, h2m⟩, h4p⟩, h4m⟩, ⟨hcov_6, hpos_6⟩⟩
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
  have hv0_eig := vecSymmK4_sound P hv0_symm (Real.sqrt (wDot2 g.χ g.w_arr c.V0 c.V0 : ℝ))
  let bkt : Fin g.χ × Fin g.χ → Fin 7 := fun p => dhBucket (P.h p.1 - P.h p.2)
  have hS_bkt : ∀ p q, bkt p ≠ bkt q → S p q = 0 := fun p q hne => by
    have hdh : P.h p.1 - P.h p.2 ≠ P.h q.1 - P.h q.2 := fun h => hne (by simp [bkt, h])
    dsimp only [S, simOfW]; rw [Matrix.of_apply, P.hT_u1 p q hdh, zero_mul]
  have hsplit := quad_split_buckets S bkt hS_bkt x
  let xb : Fin 7 → (Fin g.χ × Fin g.χ → ℝ) := fun k p => if bkt p = k then x p else 0
  have hv0_bkt : dotProduct v0_u x = dotProduct v0_u (xb 0) :=
    dotProduct_supported_bucket bkt 0 v0_u x fun p hp => hv0_supp p fun h =>
      hp (by simp [bkt, dhBucket, h])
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
  -- Bucket 0 (`dh = 0`): ONLY `0pp` deflated by `v0`!
  have hb0 : |dotProduct (xb 0) (S.mulVec (xb 0)) - μ0_r * (dotProduct v0_u (xb 0)) ^ 2| ≤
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
    have hxb0_s : ∀ p, P.h p.1 ≠ P.h p.2 → xb 0 p = 0 := fun p hne => by
      have : bkt p ≠ 0 := by
        dsimp only [bkt, dhBucket]
        have hsub : P.h p.1 - P.h p.2 ≠ 0 := sub_ne_zero.mpr hne
        split_ifs <;> first | exact absurd ‹_› hsub | decide
      simp [xb, this]
    have hG_dh : ∀ p : Fin g.χ × Fin g.χ, P.h (P.flip p.1) = P.h (P.flip p.2) ↔ P.h p.1 = P.h p.2 := fun p => by
      rw [P.hh_flip, P.hh_flip]; omega
    have hxp_s : ∀ p, P.h p.1 ≠ P.h p.2 → xp p = 0 := fun p hne => by
      simp [xp, Sig, hxb0_s p hne, hxb0_s (p.2, p.1) (Ne.symm hne)]
    have hxm_s : ∀ p, P.h p.1 ≠ P.h p.2 → xm p = 0 := fun p hne => by
      simp [xm, Sig, hxb0_s p hne, hxb0_s (p.2, p.1) (Ne.symm hne)]
    have hxpp_s : ∀ p, P.h p.1 ≠ P.h p.2 → xpp p = 0 := fun p hne => by
      simp [xpp, G, hxp_s p hne, hxp_s (P.flip p.1, P.flip p.2) (mt (hG_dh p).mp hne)]
    have hxpm_s : ∀ p, P.h p.1 ≠ P.h p.2 → xpm p = 0 := fun p hne => by
      simp [xpm, G, hxp_s p hne, hxp_s (P.flip p.1, P.flip p.2) (mt (hG_dh p).mp hne)]
    have hxmp_s : ∀ p, P.h p.1 ≠ P.h p.2 → xmp p = 0 := fun p hne => by
      simp [xmp, G, hxm_s p hne, hxm_s (P.flip p.1, P.flip p.2) (mt (hG_dh p).mp hne)]
    have hxmm_s : ∀ p, P.h p.1 ≠ P.h p.2 → xmm p = 0 := fun p hne => by
      simp [xmm, G, hxm_s p hne, hxm_s (P.flip p.1, P.flip p.2) (mt (hG_dh p).mp hne)]
    have hSig_G : ∀ p, G (Sig p) = Sig (G p) := fun _ => rfl
    have hσ_Sig : ∀ p, σ (Sig p) = σ p := fun p => by dsimp only [σ, Sig]; ring
    have hxpp_Sig : ∀ p, xpp (p.2, p.1) = (1 : ℤ) * xpp p := fun p => by
      change xpp (Sig p) = (1 : ℤ) * xpp p
      dsimp only [xpp]; rw [hSig_G, hσ_Sig]
      have h1 := hspS.1 p; have h2 := hspS.1 (G p); simp only [one_mul] at h1 h2
      rw [h1, h2]; simp
    have hxpm_Sig : ∀ p, xpm (p.2, p.1) = (1 : ℤ) * xpm p := fun p => by
      change xpm (Sig p) = (1 : ℤ) * xpm p
      dsimp only [xpm]; rw [hSig_G, hσ_Sig]
      have h1 := hspS.1 p; have h2 := hspS.1 (G p); simp only [one_mul] at h1 h2
      rw [h1, h2]; simp
    have hxmp_Sig : ∀ p, xmp (p.2, p.1) = ((-1 : ℤ) : ℝ) * xmp p := fun p => by
      change xmp (Sig p) = ((-1 : ℤ) : ℝ) * xmp p
      dsimp only [xmp]; rw [hSig_G, hσ_Sig]
      have h1 := hspS.2.1 p; have h2 := hspS.2.1 (G p); simp only [one_mul] at h1 h2
      rw [h1, h2]; simp; ring
    have hxmm_Sig : ∀ p, xmm (p.2, p.1) = ((-1 : ℤ) : ℝ) * xmm p := fun p => by
      change xmm (Sig p) = ((-1 : ℤ) : ℝ) * xmm p
      dsimp only [xmm]; rw [hSig_G, hσ_Sig]
      have h1 := hspS.2.1 p; have h2 := hspS.2.1 (G p); simp only [one_mul] at h1 h2
      rw [h1, h2]; simp; ring
    have hv0_proj : dotProduct v0_u (xb 0) = dotProduct v0_u xpp := by
      have h1 := (dotProduct_involution_eig Sig (fun _ => 1) 1 hSig2 (fun _ => by norm_num) (fun _ => rfl)
        v0_u (xb 0) (fun p => by simpa [Sig] using hv0_eig.1 p)).1 rfl
      have h2 := (dotProduct_involution_eig G σ 1 hG2 hσ2 hσG
        v0_u xp (fun p => by simpa [G, σ] using hv0_eig.2 p)).1 rfl
      exact h1.1.trans h2.1
    have h0pp_b : |dotProduct xpp (S.mulVec xpp) - μ0_r * (dotProduct v0_u xpp) ^ 2| ≤ q_r * dotProduct xpp xpp :=
      k4_chol_defl_bound P (Or.inl rfl) (Or.inl rfl) hcov_0pp hchol_0pp c.V0 hV0_eq hN0_pos
        xpp hxpp_s hxpp_Sig (fun p => by simpa [G, σ] using hspGp.1 p)
    have h0pm_b : |dotProduct xpm (S.mulVec xpm)| ≤ q_r * dotProduct xpm xpm :=
      k4_undefl_bound P (Or.inl rfl) (Or.inr rfl) h0pm xpm hxpm_s hxpm_Sig (fun p => by
        have h := hspGp.2.1 p; simp only [Int.cast_neg, Int.cast_one]; dsimp only [G, σ] at h; linarith)
    have h0mp_b : |dotProduct xmp (S.mulVec xmp)| ≤ q_r * dotProduct xmp xmp :=
      k4_undefl_bound P (Or.inr rfl) (Or.inl rfl) h0mp xmp hxmp_s hxmp_Sig (fun p => by simpa [G, σ] using hspGm.1 p)
    have h0mm_b : |dotProduct xmm (S.mulVec xmm)| ≤ q_r * dotProduct xmm xmm :=
      k4_undefl_bound P (Or.inr rfl) (Or.inr rfl) h0mm xmm hxmm_s hxmm_Sig (fun p => by
        have h := hspGm.2.1 p; simp only [Int.cast_neg, Int.cast_one]; dsimp only [G, σ] at h; linarith)
    have hq_sum : dotProduct (xb 0) (S.mulVec (xb 0)) =
        dotProduct xpp (S.mulVec xpp) + dotProduct xpm (S.mulVec xpm) +
        dotProduct xmp (S.mulVec xmp) + dotProduct xmm (S.mulVec xmm) := by
      linarith only [hspS.2.2.2, hspGp.2.2.2, hspGm.2.2.2]
    have hn_sum : dotProduct (xb 0) (xb 0) =
        dotProduct xpp xpp + dotProduct xpm xpm + dotProduct xmp xmp + dotProduct xmm xmm := by
      linarith only [hspS.2.2.1, hspGp.2.2.1, hspGm.2.2.1]
    rw [hq_sum, hn_sum, hv0_proj]
    have h1 := abs_le.mp h0pp_b; have h2 := abs_le.mp h0pm_b
    have h3 := abs_le.mp h0mp_b; have h4 := abs_le.mp h0mm_b
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Helper for undeflated `J`-split buckets (`dh = 1` and `dh = 2`)
  have hJ_bucket_gen : ∀ (dh : ℤ) (bp bm : UndeflBlockCert),
      checkJUndeflBlock g dh 1 c.q_num c.q_den bp = true →
      checkJUndeflBlock g dh (-1) c.q_num c.q_den bm = true →
      ∀ z : Fin g.χ × Fin g.χ → ℝ, (∀ p, P.h p.1 - P.h p.2 ≠ dh → z p = 0) →
        |dotProduct z (S.mulVec z)| ≤ q_r * dotProduct z z := by
    intro dh bp bm hbp hbm z hz_s
    have hspJ := quad_split_signed_involution S hS_symm J σ hJ2 hσ2 hσJ hS_J z
    set zp := fun p => (z p + σ p * z (J p)) / 2
    set zm := fun p => (z p - σ p * z (J p)) / 2
    have hJ_dh : ∀ p : Fin g.χ × Fin g.χ, P.h (P.flip p.2) - P.h (P.flip p.1) = P.h p.1 - P.h p.2 := fun p => by
      rw [P.hh_flip, P.hh_flip]; omega
    have hzp_s : ∀ p, P.h p.1 - P.h p.2 ≠ dh → zp p = 0 := fun p hne => by
      simp [zp, J, hz_s p hne, hz_s (P.flip p.2, P.flip p.1) (by rw [hJ_dh]; exact hne)]
    have hzm_s : ∀ p, P.h p.1 - P.h p.2 ≠ dh → zm p = 0 := fun p hne => by
      simp [zm, J, hz_s p hne, hz_s (P.flip p.2, P.flip p.1) (by rw [hJ_dh]; exact hne)]
    have hp_b : |dotProduct zp (S.mulVec zp)| ≤ q_r * dotProduct zp zp :=
      j_undefl_bound P (Or.inl rfl) hbp zp hzp_s (fun p => by simpa [J, σ] using hspJ.1 p)
    have hm_b : |dotProduct zm (S.mulVec zm)| ≤ q_r * dotProduct zm zm :=
      j_undefl_bound P (Or.inr rfl) hbm zm hzm_s (fun p => by
        have h := hspJ.2.1 p; simp only [Int.cast_neg, Int.cast_one]; dsimp only [J, σ] at h; linarith)
    rw [hspJ.2.2.1, hspJ.2.2.2]
    have h1 := abs_le.mp hp_b; have h2 := abs_le.mp hm_b
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb1 : |dotProduct (xb 1) (S.mulVec (xb 1))| ≤ q_r * dotProduct (xb 1) (xb 1) :=
    hJ_bucket_gen 1 c.blk_2_p c.blk_2_m h2p h2m (xb 1) fun p hne => by
      have hbne : bkt p ≠ 1 := by dsimp only [bkt, dhBucket]; split_ifs <;> first | omega | decide
      simp [xb, hbne]
  have hb2 : |dotProduct (xb 2) (S.mulVec (xb 2))| ≤ q_r * dotProduct (xb 2) (xb 2) := by
    let z : Fin g.χ × Fin g.χ → ℝ := fun p => xb 2 (Sig p)
    have hz_s : ∀ p, P.h p.1 - P.h p.2 ≠ 1 → z p = 0 := fun p hne => by
      have hbne : bkt (Sig p) ≠ 2 := by dsimp only [bkt, Sig, dhBucket]; split_ifs <;> first | omega | decide
      simp [z, xb, hbne]
    rw [← hSig_quad (xb 2), ← hSig_norm (xb 2)]
    exact hJ_bucket_gen 1 c.blk_2_p c.blk_2_m h2p h2m z hz_s
  have hb3 : |dotProduct (xb 3) (S.mulVec (xb 3))| ≤ q_r * dotProduct (xb 3) (xb 3) :=
    hJ_bucket_gen 2 c.blk_4_p c.blk_4_m h4p h4m (xb 3) fun p hne => by
      have hbne : bkt p ≠ 3 := by dsimp only [bkt, dhBucket]; split_ifs <;> first | omega | decide
      simp [xb, hbne]
  have hb4 : |dotProduct (xb 4) (S.mulVec (xb 4))| ≤ q_r * dotProduct (xb 4) (xb 4) := by
    let z : Fin g.χ × Fin g.χ → ℝ := fun p => xb 4 (Sig p)
    have hz_s : ∀ p, P.h p.1 - P.h p.2 ≠ 2 → z p = 0 := fun p hne => by
      have hbne : bkt (Sig p) ≠ 4 := by dsimp only [bkt, Sig, dhBucket]; split_ifs <;> first | omega | decide
      simp [z, xb, hbne]
    rw [← hSig_quad (xb 4), ← hSig_norm (xb 4)]
    exact hJ_bucket_gen 2 c.blk_4_p c.blk_4_m h4p h4m z hz_s
  have hb5 : |dotProduct (xb 5) (S.mulVec (xb 5))| ≤ q_r * dotProduct (xb 5) (xb 5) :=
    rawBlock_posVec_bound P hcov_6 hpos_6 (xb 5) fun p hne => by
      have hbne : bkt p ≠ 5 := by dsimp only [bkt, dhBucket]; split_ifs <;> first | omega | decide
      simp [xb, hbne]
  have hb6 : |dotProduct (xb 6) (S.mulVec (xb 6))| ≤ q_r * dotProduct (xb 6) (xb 6) := by
    let z : Fin g.χ × Fin g.χ → ℝ := fun p => xb 6 (Sig p)
    have hz_s : ∀ p, ¬(3 ≤ P.h p.1 - P.h p.2) → z p = 0 := fun p hne => by
      have hbne : bkt (Sig p) ≠ 6 := by dsimp only [bkt, Sig, dhBucket]; split_ifs <;> first | omega | decide
      simp [z, xb, hbne]
    rw [← hSig_quad (xb 6), ← hSig_norm (xb 6)]
    exact rawBlock_posVec_bound P hcov_6 hpos_6 z hz_s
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
  rw [hsum7_S, hsum7_n, hv0_bkt]
  have a0 := abs_le.mp hb0; have a1 := abs_le.mp hb1; have a2 := abs_le.mp hb2
  have a3 := abs_le.mp hb3; have a4 := abs_le.mp hb4; have a5 := abs_le.mp hb5; have a6 := abs_le.mp hb6
  exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 1200000 in
/-- Endpoint trace extraction lemma for `WSymmChordCert0` (`r_neg = 0` via `Fin 0`!). -/
lemma endpoint_trace_of_checkEndpointB
    {g : WSymmGeom} (P : WSymmGeomProps g)
    {P_arr : Array (Array (Array (Array ℤ)))} {V0 TV0 : Array (Array ℤ)}
    {L₀ : ℕ} {c_den q_num q_den μ0_num μ0_den ε0_num ε0_den F2_num F2_den : ℤ}
    {ep : EndpointBCert}
    (hL0_4 : 4 ≤ L₀) (hc_pos : 0 < c_den) (hqd_pos : 0 < q_den) (hqn_pos : 0 < q_num)
    (hμ0d_pos : 0 < μ0_den) (hε0d_pos : 0 < ε0_den) (hε0n_nn : 0 ≤ ε0_num)
    (hF2d_pos : 0 < F2_den) (hF2n_nn : 0 ≤ F2_num)
    (hq_lt_μ0 : q_num * μ0_den < μ0_num * q_den)
    (hε0_lt_gap : ε0_num * μ0_den * q_den < (μ0_num * q_den - q_num * μ0_den) * ε0_den)
    (hP_chk : checkProdArr g.χ g.A P_arr = true)
    (hN0_pos : 0 < wDot2 g.χ g.w_arr V0 V0)
    (hTV0_eq : vecOfMat2 g.χ TV0 = ((T_mps (matAOfArr g.χ g.A))ᵀ).mulVec (vecOfMat2 g.χ V0))
    (hrayT0 : μ0_num * wDot2 g.χ g.w_arr V0 V0 ≤ μ0_den * wDot2 g.χ g.w_arr V0 TV0)
    (hres0_chk : wResSq2 g.χ g.w_arr TV0 V0 μ0_num μ0_den * ε0_den * ε0_den ≤
      wDot2 g.χ g.w_arr V0 V0 * μ0_den * μ0_den * ε0_num * ε0_num)
    (hF2_chk : (traceT2Int g.χ g.A : ℚ) - ((μ0_num : ℚ) / (μ0_den : ℚ)) ^ 2 ≤ (F2_num : ℚ) / (F2_den : ℚ))
    (hS_def0 : ∀ x : Fin g.χ × Fin g.χ → ℝ,
      let S := simOfW (fun p => P.w p.1 * P.w p.2) (T_mps (matAOfArr g.χ g.A))
      let v0_u : Fin g.χ × Fin g.χ → ℝ := fun p =>
        Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V0 p / Real.sqrt (wDot2 g.χ g.w_arr V0 V0 : ℝ)
      |dotProduct x (S.mulVec x) - ((μ0_num : ℝ) / (μ0_den : ℝ)) * (dotProduct v0_u x) ^ 2| ≤
        ((q_num : ℝ) / (q_den : ℝ)) * dotProduct x x)
    (hep : checkEndpointB g P_arr V0 (wDot2 g.χ g.w_arr V0 V0) L₀ c_den q_num q_den μ0_num μ0_den ε0_num ε0_den F2_num F2_den ep = true) :
    let Am := matAOfArr g.χ g.A
    let D_r : ℝ := (ep.D_num : ℝ) / (c_den : ℝ)
    let a_r : ℝ := (ep.a_num : ℝ) / (c_den : ℝ)
    ∀ {L : ℕ}, Even L → L₀ ≤ L →
      0 < Matrix.trace ((T_mps Am) ^ L) ∧
      Matrix.trace (B_shifted Am D_r a_r * (T_mps Am) ^ (L - 2)) ≤ 0 := by
  intro Am D_r a_r L hL_even hL_ge
  unfold checkEndpointB at hep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hep
  rcases hep with ⟨⟨⟨⟨⟨hhdr_ep, hCB_chk⟩, hBV0_chk⟩, hrayB0⟩, hnBv0_chk⟩, ⟨hpert0, henv_chk⟩⟩
  unfold checkEndpointHeader at hhdr_ep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr_ep
  rcases hhdr_ep with ⟨⟨⟨⟨⟨hb0d_pos, hb0n_pos⟩, hb0ed_pos⟩, hb0en_pos⟩, hnBvd_pos⟩, hnBvn_nn⟩
  let w2 : Fin g.χ × Fin g.χ → ℝ := fun p => P.w p.1 * P.w p.2
  have hw2_pos : ∀ p, 0 < w2 p := fun p => mul_pos (P.hw_pos p.1) (P.hw_pos p.2)
  let S := simOfW w2 (T_mps Am)
  let B_S := simOfW w2 (B_shifted_symm Am D_r a_r)
  have hS_herm : S.IsHermitian := simOfW_isHermitian w2 hw2_pos (T_mps Am) P.hW_T
  have hB_symm : B_Sᵀ = B_S := by
    have hh := simOfW_isHermitian w2 hw2_pos (B_shifted_symm Am D_r a_r) (P.hW_B D_r a_r)
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have hc_r : (0 : ℝ) < (c_den : ℝ) := Int.cast_pos.mpr hc_pos
  have hqd_r : (0 : ℝ) < (q_den : ℝ) := Int.cast_pos.mpr hqd_pos
  have hμ0d_r : (0 : ℝ) < (μ0_den : ℝ) := Int.cast_pos.mpr hμ0d_pos
  have hε0d_r : (0 : ℝ) < (ε0_den : ℝ) := Int.cast_pos.mpr hε0d_pos
  have hb0d_r : (0 : ℝ) < (ep.b0_den : ℝ) := Int.cast_pos.mpr hb0d_pos
  have hb0ed_r : (0 : ℝ) < (ep.b0eff_den : ℝ) := Int.cast_pos.mpr hb0ed_pos
  have hnBvd_r : (0 : ℝ) < (ep.normBv0_den : ℝ) := Int.cast_pos.mpr hnBvd_pos
  have hF2d_r : (0 : ℝ) < (F2_den : ℝ) := Int.cast_pos.mpr hF2d_pos
  set N0 : ℤ := wDot2 g.χ g.w_arr V0 V0
  have hN0_r : (0 : ℝ) < (N0 : ℝ) := Int.cast_pos.mpr hN0_pos
  let q_r : ℝ := (q_num : ℝ) / (q_den : ℝ)
  let μ0_r : ℝ := (μ0_num : ℝ) / (μ0_den : ℝ)
  let ε0_r : ℝ := (ε0_num : ℝ) / (ε0_den : ℝ)
  let b0_r : ℝ := (ep.b0_num : ℝ) / (ep.b0_den : ℝ)
  let b0e_r : ℝ := (ep.b0eff_num : ℝ) / (ep.b0eff_den : ℝ)
  let nBv_r : ℝ := (ep.normBv0_num : ℝ) / (ep.normBv0_den : ℝ)
  let CB_r : ℝ := (ep.CB_num : ℝ) / (ep.CB_den : ℝ)
  let F2_r : ℝ := (F2_num : ℝ) / (F2_den : ℝ)
  have hCB_op : ∀ x : Fin g.χ × Fin g.χ → ℝ, |dotProduct x (B_S.mulVec x)| ≤ CB_r * dotProduct x x :=
    simOfW_B_quad_le_of_checkCB hCB_chk P.w P.hw_pos (P.hW_B D_r a_r)
  have hCB_nn : 0 ≤ CB_r := by
    unfold checkCBFactorized at hCB_chk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hCB_chk
    exact div_nonneg (Int.cast_nonneg hCB_chk.1.1.1.2) (Int.cast_pos.mpr hCB_chk.1.1.1.1.2).le
  have hBV0_eq : vecOfMat2 g.χ ep.BV0 = (2 * (c_den : ℝ)) • ((B_shifted_symm Am D_r a_r)ᵀ).mulVec (vecOfMat2 g.χ V0) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hBV0_chk p.1 p.2, applyBTransFromPEntry_cast_real hP_chk _ _ _ hc_r.ne']
  let v0_u : Fin g.χ × Fin g.χ → ℝ := fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ V0 p / Real.sqrt (N0 : ℝ)
  have hv0_unit : dotProduct v0_u v0_u = 1 := by
    have hdot : dotProduct (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ V0 p)
        (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ V0 p) = (N0 : ℝ) := (wDot2_cast_real P V0 V0).symm
    have h1 : dotProduct v0_u v0_u =
        dotProduct (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ V0 p)
          (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ V0 p) / Real.sqrt (N0 : ℝ) ^ 2 := by
      simp only [dotProduct, v0_u, Finset.sum_div]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [h1, hdot, Real.sq_sqrt hN0_r.le, div_self hN0_r.ne']
  have hS_act : S.mulVec v0_u = fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ TV0 p / Real.sqrt (N0 : ℝ) := by
    funext p
    have h := congrFun (simOfW_mulVec_of_weighted P.w P.hw_pos (T_mps Am) P.hW_T (vecOfMat2 g.χ V0)) p
    have h1 : S.mulVec v0_u p = (1 / Real.sqrt (N0 : ℝ)) * S.mulVec (fun q => Real.sqrt (w2 q) * vecOfMat2 g.χ V0 q) p := by
      have hv : v0_u = (1 / Real.sqrt (N0 : ℝ)) • fun q => Real.sqrt (w2 q) * vecOfMat2 g.χ V0 q := by
        funext q; simp [v0_u, div_eq_mul_inv, mul_comm]
      rw [hv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [h1, h, ← hTV0_eq]; ring
  have hB_act : B_S.mulVec v0_u = fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ ep.BV0 p / (2 * (c_den : ℝ) * Real.sqrt (N0 : ℝ)) := by
    funext p
    have h := congrFun (simOfW_mulVec_of_weighted P.w P.hw_pos (B_shifted_symm Am D_r a_r) (P.hW_B D_r a_r) (vecOfMat2 g.χ V0)) p
    have h1 : B_S.mulVec v0_u p = (1 / Real.sqrt (N0 : ℝ)) * B_S.mulVec (fun q => Real.sqrt (w2 q) * vecOfMat2 g.χ V0 q) p := by
      have hv : v0_u = (1 / Real.sqrt (N0 : ℝ)) • fun q => Real.sqrt (w2 q) * vecOfMat2 g.χ V0 q := by
        funext q; simp [v0_u, div_eq_mul_inv, mul_comm]
      rw [hv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have h2 : ((B_shifted_symm Am D_r a_r)ᵀ).mulVec (vecOfMat2 g.χ V0) p =
        vecOfMat2 g.χ ep.BV0 p / (2 * (c_den : ℝ)) := by
      have hc0 : (2 * (c_den : ℝ)) ≠ 0 := by positivity
      have := congrFun hBV0_eq p; simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [this, mul_div_cancel_left₀ _ hc0]
    rw [h1, h, h2]; ring
  have hq_pos : 0 < q_r := div_pos (Int.cast_pos.mpr hqn_pos) hqd_r
  have hμ0_gt : q_r < μ0_r := by rw [div_lt_div_iff₀ hqd_r hμ0d_r]; exact_mod_cast hq_lt_μ0
  have hε0_nn : 0 ≤ ε0_r := div_nonneg (Int.cast_nonneg hε0n_nn) hε0d_r.le
  have hε0_lt : ε0_r < μ0_r - q_r := by
    have h1 : (ε0_num : ℝ) * (μ0_den : ℝ) * (q_den : ℝ) <
        ((μ0_num : ℝ) * (q_den : ℝ) - (q_num : ℝ) * (μ0_den : ℝ)) * (ε0_den : ℝ) := by exact_mod_cast hε0_lt_gap
    dsimp only [ε0_r, μ0_r, q_r]
    rw [div_sub_div _ _ hμ0d_r.ne' hqd_r.ne', div_lt_div_iff₀ hε0d_r (mul_pos hμ0d_r hqd_r)]; linarith
  have hb0_pos : 0 < b0_r := div_pos (Int.cast_pos.mpr hb0n_pos) hb0d_r
  have hb0e_pos : 0 < b0e_r := div_pos (Int.cast_pos.mpr hb0en_pos) hb0ed_r
  have hnBv_nn : 0 ≤ nBv_r := div_nonneg (Int.cast_nonneg hnBvn_nn) hnBvd_r.le
  have hF2_nn : 0 ≤ F2_r := div_nonneg (Int.cast_nonneg hF2n_nn) hF2d_r.le
  have hv0_ray_ge : μ0_r ≤ dotProduct v0_u (S.mulVec v0_u) := by
    have hS_ray : dotProduct v0_u (S.mulVec v0_u) = (wDot2 g.χ g.w_arr V0 TV0 : ℝ) / (N0 : ℝ) := by
      rw [hS_act, wDot2_cast_real P V0 TV0]; simp only [dotProduct, v0_u, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hsn : Real.sqrt (N0 : ℝ) ^ 2 = (N0 : ℝ) := Real.sq_sqrt hN0_r.le
      calc (Real.sqrt (w2 p) * vecOfMat2 g.χ V0 p / Real.sqrt (N0 : ℝ)) *
            (Real.sqrt (w2 p) * vecOfMat2 g.χ TV0 p / Real.sqrt (N0 : ℝ))
          = (Real.sqrt (w2 p) * vecOfMat2 g.χ V0 p) * (Real.sqrt (w2 p) * vecOfMat2 g.χ TV0 p) / Real.sqrt (N0 : ℝ) ^ 2 := by ring
        _ = _ := by rw [hsn]
    rw [hS_ray, div_le_div_iff₀ hμ0d_r hN0_r]
    have hc : ((μ0_num * N0 : ℤ) : ℝ) ≤ ((μ0_den * wDot2 g.χ g.w_arr V0 TV0 : ℤ) : ℝ) := Int.cast_le.mpr hrayT0
    simp only [Int.cast_mul] at hc; linarith
  have hr0 : dotProduct (S.mulVec v0_u - μ0_r • v0_u) (S.mulVec v0_u - μ0_r • v0_u) ≤ ε0_r ^ 2 := by
    have hS_res : dotProduct (S.mulVec v0_u - μ0_r • v0_u) (S.mulVec v0_u - μ0_r • v0_u) =
        (wResSq2 g.χ g.w_arr TV0 V0 μ0_num μ0_den : ℝ) / ((N0 : ℝ) * (μ0_den : ℝ) ^ 2) := by
      rw [hS_act, wResSq2_cast_real P TV0 V0 μ0_num μ0_den]; simp only [dotProduct, v0_u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hsn : Real.sqrt (N0 : ℝ) ^ 2 = (N0 : ℝ) := Real.sq_sqrt hN0_r.le
      have hsn_ne : Real.sqrt (N0 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN0_r).ne'
      have hμ_ne : (μ0_den : ℝ) ≠ 0 := hμ0d_r.ne'
      dsimp only [μ0_r]; field_simp [hsn_ne, hμ_ne]; rw [hsn]; ring
    rw [hS_res]; dsimp only [ε0_r]
    rw [div_pow, div_le_div_iff₀ (mul_pos hN0_r (sq_pos_of_pos hμ0d_r)) (sq_pos_of_pos hε0d_r)]
    have hc := Int.cast_le (R := ℝ).mpr hres0_chk
    simp only [Int.cast_mul] at hc; linarith only [hc]
  have hB_v0 : dotProduct v0_u (B_S.mulVec v0_u) ≤ -b0_r := by
    have hB_ray : dotProduct v0_u (B_S.mulVec v0_u) = (wDot2 g.χ g.w_arr V0 ep.BV0 : ℝ) / (2 * (c_den : ℝ) * (N0 : ℝ)) := by
      rw [hB_act, wDot2_cast_real P V0 ep.BV0]; simp only [dotProduct, v0_u, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hsn : Real.sqrt (N0 : ℝ) ^ 2 = (N0 : ℝ) := Real.sq_sqrt hN0_r.le
      have hsn_ne : Real.sqrt (N0 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN0_r).ne'
      have hc_ne : (c_den : ℝ) ≠ 0 := hc_r.ne'
      field_simp [hsn_ne, hc_ne]; rw [hsn]; ring
    rw [hB_ray]; dsimp only [b0_r]; rw [← neg_div, div_le_div_iff₀ (by positivity) hb0d_r]
    have hc := Int.cast_le (R := ℝ).mpr hrayB0
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at hc; linarith only [hc]
  have hBv0_norm : dotProduct (B_S.mulVec v0_u) (B_S.mulVec v0_u) ≤ nBv_r ^ 2 := by
    have hB_norm : dotProduct (B_S.mulVec v0_u) (B_S.mulVec v0_u) =
        (wDot2 g.χ g.w_arr ep.BV0 ep.BV0 : ℝ) / (4 * (c_den : ℝ) ^ 2 * (N0 : ℝ)) := by
      rw [hB_act, wDot2_cast_real P ep.BV0 ep.BV0]; simp only [dotProduct, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hsn : Real.sqrt (N0 : ℝ) ^ 2 = (N0 : ℝ) := Real.sq_sqrt hN0_r.le
      have hsn_ne : Real.sqrt (N0 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN0_r).ne'
      have hc_ne : (c_den : ℝ) ≠ 0 := hc_r.ne'
      field_simp [hsn_ne, hc_ne]; rw [hsn]; ring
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
  have hF2_le : Matrix.trace (S * S) - μ0_r ^ 2 - (0 : ℝ) * ((-(-q_r - 1)) - 0) ^ 2 ≤ F2_r := by
    have htr : Matrix.trace (S * S) = (traceT2Int g.χ g.A : ℝ) := by
      rw [traceT2Int_cast_real]; dsimp only [S]
      rw [simOfW_mul w2 hw2_pos, trace_simOfW w2 hw2_pos]
    rw [htr]; simp only [zero_mul, sub_zero]
    have hq_cast := Rat.cast_le (K := ℝ).mpr hF2_chk
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast] using hq_cast
  have henv : CB_r * F2_r * q_r ^ (L₀ - 4) ≤ b0e_r * μ0_r ^ (L₀ - 2) := by
    have hq_cast := Rat.cast_le (K := ℝ).mpr henv_chk
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast] using hq_cast
  -- Apply `symm_spectral_envelope_even_multi` with `r_neg = 0` (`Fin.elim0`)!
  have hspec := symm_spectral_envelope_even_multi (r_neg := 0) (μ_max := -q_r - 1) (ε_tot := 0) (b_t := 0)
    hS_herm B_S hCB_nn hCB_op hq_pos hμ0_gt (by linarith)
    v0_u hv0_unit Fin.elim0 (fun m => Fin.elim0 m) Fin.elim0
    (fun m => Fin.elim0 m) (fun m => Fin.elim0 m)
    (fun x => by simpa only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] using hS_def0 x)
    hv0_ray_ge hε0_nn hε0_lt hr0 hB_symm hBv0_norm hnBv_nn hB_v0 hb0_pos hb0e_pos hB_v0_eff
    le_rfl (by linarith) (by simp) le_rfl (fun α => by simp) (Or.inl rfl)
    hL0_4 hF2_nn hF2_le henv hL_even hL_ge
  constructor
  · rw [← trace_simOfW w2 hw2_pos, ← simOfW_pow w2 hw2_pos]; exact hspec.1
  · rw [← trace_B_shifted_symm_eq Am D_r a_r (L - 2), ← trace_simOfW w2 hw2_pos,
      ← simOfW_mul w2 hw2_pos, ← simOfW_pow w2 hw2_pos]
    exact hspec.2

set_option maxHeartbeats 1200000 in
/-- **Master Continuous-Chord Pure-Kernel Variational Theorem (`r_neg = 0`)**:
if `checkWSymmChordCert0 c = true`, then for **EVERY real `D ∈ [D0, D1]`** and **EVERY even `L ≥ c.L₀`**,
there exists a nonzero real Cartesian variational state `ψ : Spin1Cfg L → ℝ` on concrete
`H_spin1 L _ D rotI` achieving energy per site `≤ -(a_int + a_sl * D)`! -/
theorem exists_real_cart_rayleigh_of_wSymmChordCert0 (c : WSymmChordCert0)
    (hchk : checkWSymmChordCert0 c = true)
    {a_int a_sl : ℝ}
    (ha0 : a_int + a_sl * ((c.ep0.D_num : ℝ) / (c.c_den : ℝ)) = (c.ep0.a_num : ℝ) / (c.c_den : ℝ))
    (ha1 : a_int + a_sl * ((c.ep1.D_num : ℝ) / (c.c_den : ℝ)) = (c.ep1.a_num : ℝ) / (c.c_den : ℝ)) :
    ∀ D : ℝ, ((c.ep0.D_num : ℝ) / (c.c_den : ℝ)) ≤ D → D ≤ ((c.ep1.D_num : ℝ) / (c.c_den : ℝ)) →
      ∀ {L : ℕ}, Even L → (hL_ge : c.L₀ ≤ L) →
        ∃ ψ : Spin1Cfg L → ℝ, 0 < dotProduct ψ ψ ∧
          dotProduct ψ ((H_spin1 L (by have := checkWSymmChordCert0_L0_ge_4 hchk; omega) D rotI).mulVec ψ) +
            ((a_int + a_sl * D) * (L : ℝ)) * dotProduct ψ ψ ≤ 0 := by
  unfold checkWSymmChordCert0 at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hhdr, hcore⟩, hblks⟩
  unfold checkChord0Header at hhdr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL0_4, hc_pos⟩, hD01_z⟩, hqd_pos⟩, hqn_pos⟩, hμ0d_pos⟩,
    hε0d_pos⟩, hε0n_nn⟩, hF2d_pos⟩, hF2n_nn⟩, hq_lt_μ0⟩, hε0_lt_gap⟩, hgeom_chk⟩
  unfold checkChord0Core at hcore
  simp only [forceInt_eq, Bool.and_eq_true, decide_eq_true_eq] at hcore
  rcases hcore with ⟨⟨⟨hP_chk, hV0_chk⟩, hTV0_chk⟩, hrest⟩
  rcases hrest with ⟨⟨⟨⟨⟨⟨hN0_pos, hv0_symm⟩, hrayT0⟩, hres0_chk⟩, hF2_chk⟩, hep0⟩, hep1⟩
  let g := c.geom
  let P := wSymmGeomProps_of_check hgeom_chk
  have hV0_eq : vecOfMat2 g.χ c.V0 = vecOfMat2 g.χ (expandOrbVec32 g (k4OrbitList g 1 1) c.blk_0_pp.reps c.v0_blk) := by
    funext p; simp only [vecOfMat2, expandOrbVec32, get2_ofFn]; rw [get2_eq_of_checkEqArr2 hV0_chk p.1 p.2]
  have hTV0_eq : vecOfMat2 g.χ c.TV0 = ((T_mps (matAOfArr g.χ g.A))ᵀ).mulVec (vecOfMat2 g.χ c.V0) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hTV0_chk p.1 p.2, applyTTransEntry_cast_real]
  have hcov_0pp : checkOrbitCoverage g.χ (k4Pred g 1 1) (k4OrbitList g 1 1) c.blk_0_pp.reps = true := by
    unfold checkChord0Blocks at hblks; simp only [Bool.and_eq_true] at hblks; exact hblks.1.1.1.1.1.1.1.1.1
  have hv0_supp : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 ≠ P.h p.2 →
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ c.V0 p / Real.sqrt (wDot2 g.χ g.w_arr c.V0 c.V0 : ℝ) = 0 := by
    intro p hne
    have hvec0 : vecOfMat2 g.χ c.V0 p = 0 := by
      rw [hV0_eq]; simp only [vecOfMat2, expandOrbVec32, expandOrbVec32Entry, get2_ofFn, sumIntBelow_cast_real]
      refine Finset.sum_eq_zero fun a _ => ?_
      unfold checkOrbitCoverage at hcov_0pp; simp only [Bool.and_eq_true] at hcov_0pp
      have ha := allBelow_eq_true.mp hcov_0pp.1.1 a
      simp only [Bool.and_eq_true, decide_eq_true_eq, k4Pred] at ha
      have ha_p1 : (getRep c.blk_0_pp.reps a.1).1 < g.χ := ha.1.1.1
      have ha_p2 : (getRep c.blk_0_pp.reps a.1).2 < g.χ := ha.1.1.2
      have ha_h : get1 g.h_arr (getRep c.blk_0_pp.reps a.1).1 = get1 g.h_arr (getRep c.blk_0_pp.reps a.1).2 := by
        simpa [beq_iff_eq] using ha.1.2.1.1
      have hnotmem : ∀ e ∈ k4OrbitList g 1 1 (getRep c.blk_0_pp.reps a.1),
          (e.1 == (p.1.1, p.2.1)) = false := by
        intro e he
        by_contra htf; simp only [Bool.not_eq_false, beq_iff_eq] at htf
        have hpres : get1 g.h_arr e.1.1 = get1 g.h_arr e.1.2 := by
          let p1 : Fin g.χ := ⟨(getRep c.blk_0_pp.reps a.1).1, ha_p1⟩
          let p2 : Fin g.χ := ⟨(getRep c.blk_0_pp.reps a.1).2, ha_p2⟩
          have hf1 : get1 g.h_arr (getNat g.flip_arr p1.1) = -(get1 g.h_arr p1.1 + 1) := by
            have := P.hh_flip p1; simpa [P.hh_eq, P.hflip_eq, p1] using this
          have hf2 : get1 g.h_arr (getNat g.flip_arr p2.1) = -(get1 g.h_arr p2.1 + 1) := by
            have := P.hh_flip p2; simpa [P.hh_eq, P.hflip_eq, p2] using this
          unfold k4OrbitList at he; simp only [List.mem_append, List.mem_singleton] at he
          rcases he with ((rfl | h2) | h3) | h4
          · exact ha_h
          · split_ifs at h2
            · simp at h2; rcases h2 with rfl; exact ha_h.symm
            · simp at h2
          · split_ifs at h3
            · simp at h3; rcases h3 with rfl; dsimp [gPair]; rw [hf1, hf2, ha_h]
            · simp at h3
          · split_ifs at h4
            · simp at h4; rcases h4 with rfl; dsimp [jPair]; rw [hf2, hf1, ha_h]
            · simp at h4
        rw [htf, ← P.hh_eq, ← P.hh_eq] at hpres
        exact hne hpres
      have hz := foldl_ite_zero (fun e : (ℕ × ℕ) × ℤ × Bool => e.1 == (p.1.1, p.2.1))
        (fun e => (e.2.1 * if e.2.2 = true then pow2Int (Int.toNat (get1 g.h_arr (getRep c.blk_0_pp.reps a.1).1 +
          get1 g.h_arr (getRep c.blk_0_pp.reps a.1).2 + 6)) else 32) * get1 c.v0_blk a.1)
        (k4OrbitList g 1 1 (getRep c.blk_0_pp.reps a.1)) hnotmem
      rw [hz]; simp
    simp [hvec0]
  have hS_def0 := checkChord0Blocks_bound c P hblks hV0_eq hN0_pos hv0_symm hv0_supp
  have hD01 : (c.ep0.D_num : ℝ) / (c.c_den : ℝ) < (c.ep1.D_num : ℝ) / (c.c_den : ℝ) := by
    exact div_lt_div_of_pos_right (Int.cast_lt.mpr hD01_z) (Int.cast_pos.mpr hc_pos)
  intro D hD0 hD1 L hL_even hL_ge
  have hL3 : 3 ≤ L := by omega
  have h0 := endpoint_trace_of_checkEndpointB (L₀ := c.L₀) P hL0_4 hc_pos hqd_pos hqn_pos hμ0d_pos hε0d_pos hε0n_nn
    hF2d_pos hF2n_nn hq_lt_μ0 hε0_lt_gap hP_chk hN0_pos hTV0_eq hrayT0 hres0_chk hF2_chk hS_def0 hep0 hL_even hL_ge
  have h1 := endpoint_trace_of_checkEndpointB (L₀ := c.L₀) P hL0_4 hc_pos hqd_pos hqn_pos hμ0d_pos hε0d_pos hε0n_nn
    hF2d_pos hF2n_nn hq_lt_μ0 hε0_lt_gap hP_chk hN0_pos hTV0_eq hrayT0 hres0_chk hF2_chk hS_def0 hep1 hL_even hL_ge
  exact exists_real_cart_rayleigh_of_mps_two_endpoints hL3 (matAOfArr g.χ g.A) hD01 ha0 ha1 h0.1 h0.2 h1.2 D hD0 hD1

end HaldaneMacroBand.MPSChordCert
