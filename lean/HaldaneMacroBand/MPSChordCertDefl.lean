import HaldaneMacroBand.MPSChordCert
import Mathlib.Tactic

/-!
# Deflated Continuous-Chord Pure-Kernel `W`-Symmetric MPS Certificates (`MPSChordCertDefl`)

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
Date: 2 December 2026

Extends `MPSChordCert` with two lightweight deflated continuous-chord certificates for the
far-negative and far-positive wings of the Haldane phase (`D ∈ [-0.150, -0.110]` and
`D ∈ [+0.180, +0.250]`):
1. **`WSymmChordCert1`** (`r_neg = 1`): deflates `v0` in `0pp` AND the single Néel-channel
   negative mode `v1` in `0pm` (`Δ = 0, τ_S = +1, τ_G = -1`).
2. **`WSymmChordCert2J`** (`r_neg = 2`): deflates `v0` in `0pp` AND the `Σ`-conjugate
   pair `v2, v3 = Σ v2` in `2m` (`Δ = ±2, τ_J = -1`).

Both prove, completely inside Lean 4's kernel (`decide +kernel`, zero `sorry`, zero `native_decide`),
that for EVERY real `D ∈ [D0, D1]` and EVERY even `L ≥ L₀`, there exists a nonzero real Cartesian
variational witness `ψ : Spin1Cfg L → ℝ` on concrete `H_spin1 L _ D rotI` achieving energy per site
`≤ -(a_int + a_sl * D)`.
-/

namespace HaldaneMacroBand.MPSChordCertDefl

open scoped BigOperators Matrix Kronecker
open Matrix PurityBootstrap.Spin1Hamiltonian HaldaneMacroBand.Spin1MPS
  HaldaneMacroBand.MPSCheckers HaldaneMacroBand.MPSBlockCheckers HaldaneMacroBand.MPSChordCert

/-! ## Section 1: Shared Deflated Endpoint Checker (`r_neg = 1` or `2`) -/

/-- Endpoint `B_shifted` data for a deflated chord (`r_neg = 1` or `2`), adding only
`BV_neg` and `bt_num / bt_den` on top of `EndpointBCert`. -/
structure EndpointBD1Cert where
  base : EndpointBCert
  BV_neg : Array (Array ℤ)
  bt_num : ℤ
  bt_den : ℤ

def checkEndpointBD1 (g : WSymmGeom) (P_arr : Array (Array (Array (Array ℤ))))
    (V0 Vneg : Array (Array ℤ)) (N0 Nneg : ℤ)
    (L₀ : ℕ) (c_den q_num q_den μ0_num μ0_den ε0_num ε0_den μt_num μt_den εt_num εt_den F2_num F2_den : ℤ)
    (ep : EndpointBD1Cert) : Bool :=
  checkEndpointB g P_arr V0 N0 L₀ c_den q_num q_den μ0_num μ0_den ε0_num ε0_den F2_num F2_den ep.base &&
  decide (0 < ep.bt_den) && decide (0 ≤ ep.bt_num) &&
  checkEqArr2 g.χ ep.BV_neg (applyBTransFromPEntry g.χ P_arr ep.base.D_num ep.base.a_num c_den Vneg) &&
  decide (ep.bt_den * wDot2 g.χ g.w_arr Vneg ep.BV_neg ≤ -(2 * c_den * ep.bt_num * Nneg)) &&
  (let qQ : ℚ := (q_num : ℚ) / (q_den : ℚ)
   let μtQ : ℚ := (μt_num : ℚ) / (μt_den : ℚ)
   let εtQ : ℚ := (εt_num : ℚ) / (εt_den : ℚ)
   let btQ : ℚ := (ep.bt_num : ℚ) / (ep.bt_den : ℚ)
   let CBQ : ℚ := (ep.base.CB_num : ℚ) / (ep.base.CB_den : ℚ)
   let δtQ : ℚ := εtQ / ((-μtQ) - εtQ - qQ)
   decide ((1 - δtQ ^ 2) * (-btQ) + (2 * δtQ + δtQ ^ 2) * CBQ ≤ 0))

/-! ## Section 2: `WSymmChordCert1` (`r_neg = 1`, Deflating `v1` in `0pm`) -/

structure WSymmChordCert1 where
  geom : WSymmGeom
  L₀ : ℕ
  c_den : ℤ
  q_num : ℤ
  q_den : ℤ
  μ0_num : ℤ
  μ0_den : ℤ
  ε0_num : ℤ
  ε0_den : ℤ
  μ1_num : ℤ
  μ1_den : ℤ
  ε1_num : ℤ
  ε1_den : ℤ
  F2_num : ℤ
  F2_den : ℤ
  v0_blk : Array ℤ
  v1_blk : Array ℤ
  P_arr : Array (Array (Array (Array ℤ)))
  V0 : Array (Array ℤ)
  TV0 : Array (Array ℤ)
  V1 : Array (Array ℤ)
  TV1 : Array (Array ℤ)
  ep0 : EndpointBD1Cert
  ep1 : EndpointBD1Cert
  blk_0_pp  : CholBlockCert
  blk_0_pm  : CholBlockCert
  blk_0_mp  : UndeflBlockCert
  blk_0_mm  : UndeflBlockCert
  blk_2_p   : UndeflBlockCert
  blk_2_m   : UndeflBlockCert
  blk_4_p   : UndeflBlockCert
  blk_4_m   : UndeflBlockCert
  blk_6_raw : PosVecBlockCert

def checkChord1Header (c : WSymmChordCert1) : Bool :=
  decide (4 ≤ c.L₀) &&
  decide (0 < c.c_den) && decide (c.ep0.base.D_num < c.ep1.base.D_num) &&
  decide (0 < c.q_den) && decide (0 < c.q_num) &&
  decide (0 < c.μ0_den) && decide (0 < c.ε0_den) && decide (0 ≤ c.ε0_num) &&
  decide (0 < c.μ1_den) && decide (0 < c.ε1_den) && decide (0 ≤ c.ε1_num) &&
  decide (0 < c.F2_den) && decide (0 ≤ c.F2_num) &&
  decide (c.q_num * c.μ0_den < c.μ0_num * c.q_den) &&
  decide (c.μ1_num * c.q_den < -(c.q_num * c.μ1_den)) &&
  decide (c.ε0_num * c.μ0_den * c.q_den < (c.μ0_num * c.q_den - c.q_num * c.μ0_den) * c.ε0_den) &&
  decide (c.ε1_num * c.μ1_den * c.q_den < (-(c.μ1_num * c.q_den) - c.q_num * c.μ1_den) * c.ε1_den) &&
  checkWSymmGeom c.geom

def checkChord1P (c : WSymmChordCert1) : Bool :=
  checkProdArr c.geom.χ c.geom.A c.P_arr

def checkChord1Vecs (c : WSymmChordCert1) : Bool :=
  let g := c.geom
  checkEqArr2 g.χ c.V0 (expandOrbVec32Entry g (k4OrbitList g 1 1) c.blk_0_pp.reps c.v0_blk) &&
  checkEqArr2 g.χ c.V1 (expandOrbVec32Entry g (k4OrbitList g 1 (-1)) c.blk_0_pm.reps c.v1_blk) &&
  checkEqArr2 g.χ c.TV0 (applyTTransEntry g.χ g.A c.V0) &&
  checkEqArr2 g.χ c.TV1 (applyTTransEntry g.χ g.A c.V1) &&
  forceInt (wDot2 g.χ g.w_arr c.V0 c.V0) fun N0 =>
  forceInt (wDot2 g.χ g.w_arr c.V1 c.V1) fun N1 =>
    decide (0 < N0) && decide (0 < N1) &&
    checkVecSymmK4 g 1 1 c.V0 && checkVecSymmK4 g 1 (-1) c.V1 &&
    decide (c.μ0_num * N0 ≤ c.μ0_den * wDot2 g.χ g.w_arr c.V0 c.TV0) &&
    decide (wResSq2 g.χ g.w_arr c.TV0 c.V0 c.μ0_num c.μ0_den * c.ε0_den * c.ε0_den ≤
      N0 * c.μ0_den * c.μ0_den * c.ε0_num * c.ε0_num) &&
    decide (wResSq2 g.χ g.w_arr c.TV1 c.V1 c.μ1_num c.μ1_den * c.ε1_den * c.ε1_den ≤
      N1 * c.μ1_den * c.μ1_den * c.ε1_num * c.ε1_num) &&
    (let μ0Q : ℚ := (c.μ0_num : ℚ) / (c.μ0_den : ℚ)
     let μ1Q : ℚ := (c.μ1_num : ℚ) / (c.μ1_den : ℚ)
     let ε1Q : ℚ := (c.ε1_num : ℚ) / (c.ε1_den : ℚ)
     let F2Q : ℚ := (c.F2_num : ℚ) / (c.F2_den : ℚ)
     decide ((traceT2Int g.χ g.A : ℚ) - μ0Q ^ 2 - ((-μ1Q) - ε1Q) ^ 2 ≤ F2Q))

def checkChord1Ep (c : WSymmChordCert1) (ep : EndpointBD1Cert) : Bool :=
  let g := c.geom
  forceInt (wDot2 g.χ g.w_arr c.V0 c.V0) fun N0 =>
  forceInt (wDot2 g.χ g.w_arr c.V1 c.V1) fun N1 =>
    checkEndpointBD1 g c.P_arr c.V0 c.V1 N0 N1 c.L₀ c.c_den c.q_num c.q_den
      c.μ0_num c.μ0_den c.ε0_num c.ε0_den c.μ1_num c.μ1_den c.ε1_num c.ε1_den c.F2_num c.F2_den ep

def checkChord1Core (c : WSymmChordCert1) : Bool :=
  let g := c.geom
  checkProdArr g.χ g.A c.P_arr &&
  checkEqArr2 g.χ c.V0 (expandOrbVec32Entry g (k4OrbitList g 1 1) c.blk_0_pp.reps c.v0_blk) &&
  checkEqArr2 g.χ c.V1 (expandOrbVec32Entry g (k4OrbitList g 1 (-1)) c.blk_0_pm.reps c.v1_blk) &&
  checkEqArr2 g.χ c.TV0 (applyTTransEntry g.χ g.A c.V0) &&
  checkEqArr2 g.χ c.TV1 (applyTTransEntry g.χ g.A c.V1) &&
  forceInt (wDot2 g.χ g.w_arr c.V0 c.V0) fun N0 =>
  forceInt (wDot2 g.χ g.w_arr c.V1 c.V1) fun N1 =>
    decide (0 < N0) && decide (0 < N1) &&
    checkVecSymmK4 g 1 1 c.V0 && checkVecSymmK4 g 1 (-1) c.V1 &&
    decide (c.μ0_num * N0 ≤ c.μ0_den * wDot2 g.χ g.w_arr c.V0 c.TV0) &&
    decide (wResSq2 g.χ g.w_arr c.TV0 c.V0 c.μ0_num c.μ0_den * c.ε0_den * c.ε0_den ≤
      N0 * c.μ0_den * c.μ0_den * c.ε0_num * c.ε0_num) &&
    decide (wResSq2 g.χ g.w_arr c.TV1 c.V1 c.μ1_num c.μ1_den * c.ε1_den * c.ε1_den ≤
      N1 * c.μ1_den * c.μ1_den * c.ε1_num * c.ε1_num) &&
    (let μ0Q : ℚ := (c.μ0_num : ℚ) / (c.μ0_den : ℚ)
     let μ1Q : ℚ := (c.μ1_num : ℚ) / (c.μ1_den : ℚ)
     let ε1Q : ℚ := (c.ε1_num : ℚ) / (c.ε1_den : ℚ)
     let F2Q : ℚ := (c.F2_num : ℚ) / (c.F2_den : ℚ)
     decide ((traceT2Int g.χ g.A : ℚ) - μ0Q ^ 2 - ((-μ1Q) - ε1Q) ^ 2 ≤ F2Q)) &&
    checkEndpointBD1 g c.P_arr c.V0 c.V1 N0 N1 c.L₀ c.c_den c.q_num c.q_den
      c.μ0_num c.μ0_den c.ε0_num c.ε0_den c.μ1_num c.μ1_den c.ε1_num c.ε1_den c.F2_num c.F2_den c.ep0 &&
    checkEndpointBD1 g c.P_arr c.V0 c.V1 N0 N1 c.L₀ c.c_den c.q_num c.q_den
      c.μ0_num c.μ0_den c.ε0_num c.ε0_den c.μ1_num c.μ1_den c.ε1_num c.ε1_den c.F2_num c.F2_den c.ep1

lemma checkChord1Core_of_parts (c : WSymmChordCert1)
    (hP : checkChord1P c = true) (hV : checkChord1Vecs c = true)
    (h0 : checkChord1Ep c c.ep0 = true) (h1 : checkChord1Ep c c.ep1 = true) :
    checkChord1Core c = true := by
  unfold checkChord1P at hP
  unfold checkChord1Vecs at hV
  unfold checkChord1Ep at h0 h1
  unfold checkChord1Core
  simp only [forceInt_eq, Bool.and_eq_true] at hV h0 h1 ⊢
  tauto

def checkChord1Blocks (c : WSymmChordCert1) : Bool :=
  let g := c.geom
  (checkOrbitCoverage g.χ (k4Pred g 1 1) (k4OrbitList g 1 1) c.blk_0_pp.reps &&
   checkBlockCholPair c.blk_0_pp.reps.size
     (orbW g (k4OrbitList g 1 1) c.blk_0_pp.reps) (orbM g (k4OrbitList g 1 1) c.blk_0_pp.reps)
     true c.v0_blk c.μ0_num c.μ0_den c.q_num c.q_den
     c.blk_0_pp.sc_p_num c.blk_0_pp.sc_p_den c.blk_0_pp.sc_m_num c.blk_0_pp.sc_m_den
     c.blk_0_pp.L_p c.blk_0_pp.L_m) &&
  (checkOrbitCoverage g.χ (k4Pred g 1 (-1)) (k4OrbitList g 1 (-1)) c.blk_0_pm.reps &&
   checkBlockCholPair c.blk_0_pm.reps.size
     (orbW g (k4OrbitList g 1 (-1)) c.blk_0_pm.reps) (orbM g (k4OrbitList g 1 (-1)) c.blk_0_pm.reps)
     true c.v1_blk c.μ1_num c.μ1_den c.q_num c.q_den
     c.blk_0_pm.sc_p_num c.blk_0_pm.sc_p_den c.blk_0_pm.sc_m_num c.blk_0_pm.sc_m_den
     c.blk_0_pm.L_p c.blk_0_pm.L_m) &&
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

def checkWSymmChordCert1 (c : WSymmChordCert1) : Bool :=
  checkChord1Header c && checkChord1Core c && checkChord1Blocks c

lemma checkWSymmChordCert1_L0_ge_4 {c : WSymmChordCert1} (h : checkWSymmChordCert1 c = true) :
    4 ≤ c.L₀ := by
  unfold checkWSymmChordCert1 checkChord1Header at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  tauto

/-! ## Section 3: `WSymmChordCert2J` (`r_neg = 2`, Deflating `v2, v3 = Σ v2` in `2m`) -/

structure WSymmChordCert2J where
  geom : WSymmGeom
  L₀ : ℕ
  c_den : ℤ
  q_num : ℤ
  q_den : ℤ
  μ0_num : ℤ
  μ0_den : ℤ
  ε0_num : ℤ
  ε0_den : ℤ
  μ2_num : ℤ
  μ2_den : ℤ
  εt_num : ℤ
  εt_den : ℤ
  F2_num : ℤ
  F2_den : ℤ
  v0_blk : Array ℤ
  v2_blk : Array ℤ
  P_arr : Array (Array (Array (Array ℤ)))
  V0 : Array (Array ℤ)
  TV0 : Array (Array ℤ)
  V2 : Array (Array ℤ)
  TV2 : Array (Array ℤ)
  ep0 : EndpointBD1Cert
  ep1 : EndpointBD1Cert
  blk_0_pp  : CholBlockCert
  blk_0_pm  : UndeflBlockCert
  blk_0_mp  : UndeflBlockCert
  blk_0_mm  : UndeflBlockCert
  blk_2_p   : UndeflBlockCert
  blk_2_m   : CholBlockCert
  blk_4_p   : UndeflBlockCert
  blk_4_m   : UndeflBlockCert
  blk_6_raw : PosVecBlockCert

def checkChord2JHeader (c : WSymmChordCert2J) : Bool :=
  decide (4 ≤ c.L₀) &&
  decide (0 < c.c_den) && decide (c.ep0.base.D_num < c.ep1.base.D_num) &&
  decide (0 < c.q_den) && decide (0 < c.q_num) &&
  decide (0 < c.μ0_den) && decide (0 < c.ε0_den) && decide (0 ≤ c.ε0_num) &&
  decide (0 < c.μ2_den) && decide (0 < c.εt_den) && decide (0 ≤ c.εt_num) &&
  decide (0 < c.F2_den) && decide (0 ≤ c.F2_num) &&
  decide (c.q_num * c.μ0_den < c.μ0_num * c.q_den) &&
  decide (c.μ2_num * c.q_den < -(c.q_num * c.μ2_den)) &&
  decide (c.ε0_num * c.μ0_den * c.q_den < (c.μ0_num * c.q_den - c.q_num * c.μ0_den) * c.ε0_den) &&
  decide (c.εt_num * c.μ2_den * c.q_den < (-(c.μ2_num * c.q_den) - c.q_num * c.μ2_den) * c.εt_den) &&
  checkWSymmGeom c.geom

def checkChord2JP (c : WSymmChordCert2J) : Bool :=
  checkProdArr c.geom.χ c.geom.A c.P_arr

def checkChord2JVecs (c : WSymmChordCert2J) : Bool :=
  let g := c.geom
  checkEqArr2 g.χ c.V0 (expandOrbVec32Entry g (k4OrbitList g 1 1) c.blk_0_pp.reps c.v0_blk) &&
  checkEqArr2 g.χ c.V2 (expandOrbVec32Entry g (jOrbitList g (-1)) c.blk_2_m.reps c.v2_blk) &&
  checkEqArr2 g.χ c.TV0 (applyTTransEntry g.χ g.A c.V0) &&
  checkEqArr2 g.χ c.TV2 (applyTTransEntry g.χ g.A c.V2) &&
  forceInt (wDot2 g.χ g.w_arr c.V0 c.V0) fun N0 =>
  forceInt (wDot2 g.χ g.w_arr c.V2 c.V2) fun N2 =>
    decide (0 < N0) && decide (0 < N2) &&
    checkVecSymmK4 g 1 1 c.V0 && checkVecSymmJ g (-1) c.V2 &&
    decide (c.μ0_num * N0 ≤ c.μ0_den * wDot2 g.χ g.w_arr c.V0 c.TV0) &&
    decide (wResSq2 g.χ g.w_arr c.TV0 c.V0 c.μ0_num c.μ0_den * c.ε0_den * c.ε0_den ≤
      N0 * c.μ0_den * c.μ0_den * c.ε0_num * c.ε0_num) &&
    decide (2 * wResSq2 g.χ g.w_arr c.TV2 c.V2 c.μ2_num c.μ2_den * c.εt_den * c.εt_den ≤
      N2 * c.μ2_den * c.μ2_den * c.εt_num * c.εt_num) &&
    (let μ0Q : ℚ := (c.μ0_num : ℚ) / (c.μ0_den : ℚ)
     let μ2Q : ℚ := (c.μ2_num : ℚ) / (c.μ2_den : ℚ)
     let εtQ : ℚ := (c.εt_num : ℚ) / (c.εt_den : ℚ)
     let F2Q : ℚ := (c.F2_num : ℚ) / (c.F2_den : ℚ)
     decide ((traceT2Int g.χ g.A : ℚ) - μ0Q ^ 2 - 2 * ((-μ2Q) - εtQ) ^ 2 ≤ F2Q))

def checkChord2JEp (c : WSymmChordCert2J) (ep : EndpointBD1Cert) : Bool :=
  let g := c.geom
  forceInt (wDot2 g.χ g.w_arr c.V0 c.V0) fun N0 =>
  forceInt (wDot2 g.χ g.w_arr c.V2 c.V2) fun N2 =>
    checkEndpointBD1 g c.P_arr c.V0 c.V2 N0 N2 c.L₀ c.c_den c.q_num c.q_den
      c.μ0_num c.μ0_den c.ε0_num c.ε0_den c.μ2_num c.μ2_den c.εt_num c.εt_den c.F2_num c.F2_den ep

def checkChord2JCore (c : WSymmChordCert2J) : Bool :=
  let g := c.geom
  checkProdArr g.χ g.A c.P_arr &&
  checkEqArr2 g.χ c.V0 (expandOrbVec32Entry g (k4OrbitList g 1 1) c.blk_0_pp.reps c.v0_blk) &&
  checkEqArr2 g.χ c.V2 (expandOrbVec32Entry g (jOrbitList g (-1)) c.blk_2_m.reps c.v2_blk) &&
  checkEqArr2 g.χ c.TV0 (applyTTransEntry g.χ g.A c.V0) &&
  checkEqArr2 g.χ c.TV2 (applyTTransEntry g.χ g.A c.V2) &&
  forceInt (wDot2 g.χ g.w_arr c.V0 c.V0) fun N0 =>
  forceInt (wDot2 g.χ g.w_arr c.V2 c.V2) fun N2 =>
    decide (0 < N0) && decide (0 < N2) &&
    checkVecSymmK4 g 1 1 c.V0 && checkVecSymmJ g (-1) c.V2 &&
    decide (c.μ0_num * N0 ≤ c.μ0_den * wDot2 g.χ g.w_arr c.V0 c.TV0) &&
    decide (wResSq2 g.χ g.w_arr c.TV0 c.V0 c.μ0_num c.μ0_den * c.ε0_den * c.ε0_den ≤
      N0 * c.μ0_den * c.μ0_den * c.ε0_num * c.ε0_num) &&
    decide (2 * wResSq2 g.χ g.w_arr c.TV2 c.V2 c.μ2_num c.μ2_den * c.εt_den * c.εt_den ≤
      N2 * c.μ2_den * c.μ2_den * c.εt_num * c.εt_num) &&
    (let μ0Q : ℚ := (c.μ0_num : ℚ) / (c.μ0_den : ℚ)
     let μ2Q : ℚ := (c.μ2_num : ℚ) / (c.μ2_den : ℚ)
     let εtQ : ℚ := (c.εt_num : ℚ) / (c.εt_den : ℚ)
     let F2Q : ℚ := (c.F2_num : ℚ) / (c.F2_den : ℚ)
     decide ((traceT2Int g.χ g.A : ℚ) - μ0Q ^ 2 - 2 * ((-μ2Q) - εtQ) ^ 2 ≤ F2Q)) &&
    checkEndpointBD1 g c.P_arr c.V0 c.V2 N0 N2 c.L₀ c.c_den c.q_num c.q_den
      c.μ0_num c.μ0_den c.ε0_num c.ε0_den c.μ2_num c.μ2_den c.εt_num c.εt_den c.F2_num c.F2_den c.ep0 &&
    checkEndpointBD1 g c.P_arr c.V0 c.V2 N0 N2 c.L₀ c.c_den c.q_num c.q_den
      c.μ0_num c.μ0_den c.ε0_num c.ε0_den c.μ2_num c.μ2_den c.εt_num c.εt_den c.F2_num c.F2_den c.ep1

lemma checkChord2JCore_of_parts (c : WSymmChordCert2J)
    (hP : checkChord2JP c = true) (hV : checkChord2JVecs c = true)
    (h0 : checkChord2JEp c c.ep0 = true) (h1 : checkChord2JEp c c.ep1 = true) :
    checkChord2JCore c = true := by
  unfold checkChord2JP at hP
  unfold checkChord2JVecs at hV
  unfold checkChord2JEp at h0 h1
  unfold checkChord2JCore
  simp only [forceInt_eq, Bool.and_eq_true] at hV h0 h1 ⊢
  tauto

def checkChord2JBlocks (c : WSymmChordCert2J) : Bool :=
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
  (checkOrbitCoverage g.χ (jPredC g 1 (-1)) (jOrbitList g (-1)) c.blk_2_m.reps &&
   checkBlockCholPair c.blk_2_m.reps.size
     (orbW g (jOrbitList g (-1)) c.blk_2_m.reps) (orbM g (jOrbitList g (-1)) c.blk_2_m.reps)
     true c.v2_blk c.μ2_num c.μ2_den c.q_num c.q_den
     c.blk_2_m.sc_p_num c.blk_2_m.sc_p_den c.blk_2_m.sc_m_num c.blk_2_m.sc_m_den
     c.blk_2_m.L_p c.blk_2_m.L_m) &&
  checkJUndeflBlock g 2 1 c.q_num c.q_den c.blk_4_p &&
  checkJUndeflBlock g 2 (-1) c.q_num c.q_den c.blk_4_m &&
  (checkOrbitCoverage g.χ (rawPredC g) (fun p => [(p, 1, false)]) c.blk_6_raw.reps &&
   checkPosVecFn c.blk_6_raw.reps.size
     (orbM g (fun p => [(p, 1, false)]) c.blk_6_raw.reps)
     (orbW g (fun p => [(p, 1, false)]) c.blk_6_raw.reps)
     c.blk_6_raw.u_vec c.q_num c.q_den)

def checkWSymmChordCert2J (c : WSymmChordCert2J) : Bool :=
  checkChord2JHeader c && checkChord2JCore c && checkChord2JBlocks c

lemma checkWSymmChordCert2J_L0_ge_4 {c : WSymmChordCert2J} (h : checkWSymmChordCert2J c = true) :
    4 ≤ c.L₀ := by
  unfold checkWSymmChordCert2J checkChord2JHeader at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  tauto

/-! ## Section 4: Shared Support & Block-Bound Helpers -/

private lemma k4_pres_h_aux {g : WSymmGeom} (P : WSymmGeomProps g)
    (τS τG : ℤ) (p : ℕ × ℕ) (e : (ℕ × ℕ) × ℤ × Bool)
    (hp1 : p.1 < g.χ) (hp2 : p.2 < g.χ) (he : e ∈ k4OrbitList g τS τG p)
    (hh : get1 g.h_arr p.1 = get1 g.h_arr p.2) : get1 g.h_arr e.1.1 = get1 g.h_arr e.1.2 := by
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

private lemma j_pres_dh_aux {g : WSymmGeom} (P : WSymmGeomProps g)
    (dh τ : ℤ) (p : ℕ × ℕ) (e : (ℕ × ℕ) × ℤ × Bool)
    (hp1 : p.1 < g.χ) (hp2 : p.2 < g.χ) (he : e ∈ jOrbitList g τ p)
    (hh : get1 g.h_arr p.1 - get1 g.h_arr p.2 = dh) : get1 g.h_arr e.1.1 - get1 g.h_arr e.1.2 = dh := by
  let p1 : Fin g.χ := ⟨p.1, hp1⟩; let p2 : Fin g.χ := ⟨p.2, hp2⟩
  have hf1 : get1 g.h_arr (getNat g.flip_arr p.1) = -(get1 g.h_arr p.1 + 1) := by
    have := P.hh_flip p1; simpa [P.hh_eq, P.hflip_eq, p1] using this
  have hf2 : get1 g.h_arr (getNat g.flip_arr p.2) = -(get1 g.h_arr p.2 + 1) := by
    have := P.hh_flip p2; simpa [P.hh_eq, P.hflip_eq, p2] using this
  unfold jOrbitList at he; split_ifs at he
  · simp at he; rcases he with rfl; exact hh
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl; exact hh; dsimp [jPair]; rw [hf2, hf1]; omega

private lemma k4_unit_supp {g : WSymmGeom} (P : WSymmGeomProps g)
    (τS τG : ℤ) (reps : Array (ℕ × ℕ)) (v_blk : Array ℤ) (V : Array (Array ℤ)) (N : ℤ)
    (hcov : checkOrbitCoverage g.χ (k4Pred g τS τG) (k4OrbitList g τS τG) reps = true)
    (hVeq : vecOfMat2 g.χ V = vecOfMat2 g.χ (expandOrbVec32 g (k4OrbitList g τS τG) reps v_blk)) :
    ∀ p : Fin g.χ × Fin g.χ, P.h p.1 ≠ P.h p.2 →
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V p / Real.sqrt (N : ℝ) = 0 := by
  intro p hne
  have hvec0 : vecOfMat2 g.χ V p = 0 := by
    rw [hVeq]; simp only [vecOfMat2, expandOrbVec32, expandOrbVec32Entry, get2_ofFn, sumIntBelow_cast_real]
    refine Finset.sum_eq_zero fun a _ => ?_
    unfold checkOrbitCoverage at hcov; simp only [Bool.and_eq_true] at hcov
    have ha := allBelow_eq_true.mp hcov.1.1 a
    simp only [Bool.and_eq_true, decide_eq_true_eq, k4Pred, beq_iff_eq] at ha
    have hz := foldl_ite_zero (fun e : (ℕ × ℕ) × ℤ × Bool => e.1 == (p.1.1, p.2.1))
      (fun e => e.2.1 * (if e.2.2 then pow2Int (Int.toNat (get1 g.h_arr (getRep reps a.1).1 +
        get1 g.h_arr (getRep reps a.1).2 + 6)) else 32) * get1 v_blk a.1)
      (k4OrbitList g τS τG (getRep reps a.1)) fun e he => by
        have hhe := k4_pres_h_aux P τS τG _ e ha.1.1.1 ha.1.1.2 he ha.1.2.1.1.1
        exact beq_false_of_ne fun h => hne (by
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          simp only at h1 h2; rw [P.hh_eq, P.hh_eq, ← h1, ← h2]; exact hhe)
    rw [hz, Int.cast_zero]
  simp [hvec0]

private lemma j1_unit_supp {g : WSymmGeom} (P : WSymmGeomProps g)
    (τ : ℤ) (reps : Array (ℕ × ℕ)) (v_blk : Array ℤ) (V : Array (Array ℤ)) (N : ℤ)
    (hcov : checkOrbitCoverage g.χ (jPredC g 1 τ) (jOrbitList g τ) reps = true)
    (hVeq : vecOfMat2 g.χ V = vecOfMat2 g.χ (expandOrbVec32 g (jOrbitList g τ) reps v_blk)) :
    ∀ p : Fin g.χ × Fin g.χ, P.h p.1 - P.h p.2 ≠ 1 →
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V p / Real.sqrt (N : ℝ) = 0 := by
  intro p hne
  have hvec0 : vecOfMat2 g.χ V p = 0 := by
    rw [hVeq]; simp only [vecOfMat2, expandOrbVec32, expandOrbVec32Entry, get2_ofFn, sumIntBelow_cast_real]
    refine Finset.sum_eq_zero fun a _ => ?_
    unfold checkOrbitCoverage at hcov; simp only [Bool.and_eq_true] at hcov
    have ha := allBelow_eq_true.mp hcov.1.1 a
    simp only [Bool.and_eq_true, decide_eq_true_eq, jPredC, beq_iff_eq] at ha
    have hz := foldl_ite_zero (fun e : (ℕ × ℕ) × ℤ × Bool => e.1 == (p.1.1, p.2.1))
      (fun e => e.2.1 * (if e.2.2 then pow2Int (Int.toNat (get1 g.h_arr (getRep reps a.1).1 +
        get1 g.h_arr (getRep reps a.1).2 + 6)) else 32) * get1 v_blk a.1)
      (jOrbitList g τ (getRep reps a.1)) fun e he => by
        have hhe := j_pres_dh_aux P 1 τ _ e ha.1.1.1 ha.1.1.2 he ha.1.2.1
        exact beq_false_of_ne fun h => hne (by
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          simp only at h1 h2; rw [P.hh_eq, P.hh_eq, ← h1, ← h2]; exact hhe)
    rw [hz, Int.cast_zero]
  simp [hvec0]

/-! ## Section 5: Generic Endpoint Trace Extraction for `r_neg = 1` or `2` -/

set_option maxHeartbeats 1200000 in
private lemma endpoint_trace_defl_generic
    {g : WSymmGeom} (P : WSymmGeomProps g)
    {P_arr : Array (Array (Array (Array ℤ)))} {V0 TV0 Vneg : Array (Array ℤ)}
    {L₀ : ℕ} {c_den q_num q_den μ0_num μ0_den ε0_num ε0_den μt_num μt_den εt_num εt_den F2_num F2_den : ℤ}
    {ep : EndpointBD1Cert} {r_neg : ℕ} (hr_pos : 0 < r_neg)
    (v_neg : Fin r_neg → (Fin g.χ × Fin g.χ → ℝ))
    (hL0_4 : 4 ≤ L₀) (hc_pos : 0 < c_den) (hqd_pos : 0 < q_den) (hqn_pos : 0 < q_num)
    (hμ0d_pos : 0 < μ0_den) (hε0d_pos : 0 < ε0_den) (hε0n_nn : 0 ≤ ε0_num)
    (hμtd_pos : 0 < μt_den) (hεtd_pos : 0 < εt_den) (hεtn_nn : 0 ≤ εt_num)
    (hF2d_pos : 0 < F2_den) (hF2n_nn : 0 ≤ F2_num)
    (hq_lt_μ0 : q_num * μ0_den < μ0_num * q_den)
    (hμt_lt_nq : μt_num * q_den < -(q_num * μt_den))
    (hε0_lt_gap : ε0_num * μ0_den * q_den < (μ0_num * q_den - q_num * μ0_den) * ε0_den)
    (hεt_lt_gap : εt_num * μt_den * q_den < (-(μt_num * q_den) - q_num * μt_den) * εt_den)
    (hP_chk : checkProdArr g.χ g.A P_arr = true)
    (hN0_pos : 0 < wDot2 g.χ g.w_arr V0 V0) (hNneg_pos : 0 < wDot2 g.χ g.w_arr Vneg Vneg)
    (hTV0_eq : vecOfMat2 g.χ TV0 = ((T_mps (matAOfArr g.χ g.A))ᵀ).mulVec (vecOfMat2 g.χ V0))
    (hrayT0 : μ0_num * wDot2 g.χ g.w_arr V0 V0 ≤ μ0_den * wDot2 g.χ g.w_arr V0 TV0)
    (hres0_chk : wResSq2 g.χ g.w_arr TV0 V0 μ0_num μ0_den * ε0_den * ε0_den ≤
      wDot2 g.χ g.w_arr V0 V0 * μ0_den * μ0_den * ε0_num * ε0_num)
    (hF2_chk : (traceT2Int g.χ g.A : ℚ) - ((μ0_num : ℚ) / (μ0_den : ℚ)) ^ 2 -
      (r_neg : ℚ) * ((-((μt_num : ℚ) / (μt_den : ℚ))) - (εt_num : ℚ) / (εt_den : ℚ)) ^ 2 ≤ (F2_num : ℚ) / (F2_den : ℚ))
    (hvneg_orth : ∀ m m' : Fin r_neg, dotProduct (v_neg m) (v_neg m') = if m = m' then 1 else 0)
    (hv0_neg_orth : ∀ m : Fin r_neg,
      dotProduct (fun p => Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V0 p /
        Real.sqrt (wDot2 g.χ g.w_arr V0 V0 : ℝ)) (v_neg m) = 0)
    (hS_def : ∀ x : Fin g.χ × Fin g.χ → ℝ,
      let S := simOfW (fun p => P.w p.1 * P.w p.2) (T_mps (matAOfArr g.χ g.A))
      let v0_u : Fin g.χ × Fin g.χ → ℝ := fun p =>
        Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ V0 p / Real.sqrt (wDot2 g.χ g.w_arr V0 V0 : ℝ)
      |dotProduct x (S.mulVec x) - ((μ0_num : ℝ) / (μ0_den : ℝ)) * (dotProduct v0_u x) ^ 2 -
        ∑ m : Fin r_neg, ((μt_num : ℝ) / (μt_den : ℝ)) * (dotProduct (v_neg m) x) ^ 2| ≤
        ((q_num : ℝ) / (q_den : ℝ)) * dotProduct x x)
    (hrt : (∑ m : Fin r_neg,
      let S := simOfW (fun p => P.w p.1 * P.w p.2) (T_mps (matAOfArr g.χ g.A))
      dotProduct (S.mulVec (v_neg m) - ((μt_num : ℝ) / (μt_den : ℝ)) • v_neg m)
        (S.mulVec (v_neg m) - ((μt_num : ℝ) / (μt_den : ℝ)) • v_neg m)) ≤ ((εt_num : ℝ) / (εt_den : ℝ)) ^ 2)
    (hB_vneg_lift : ∀ (B_S : Matrix (Fin g.χ × Fin g.χ) (Fin g.χ × Fin g.χ) ℝ) (bt : ℝ),
      B_S = simOfW (fun p => P.w p.1 * P.w p.2)
        (B_shifted_symm (matAOfArr g.χ g.A) ((ep.base.D_num : ℝ) / (c_den : ℝ)) ((ep.base.a_num : ℝ) / (c_den : ℝ))) →
      dotProduct (fun p => Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ Vneg p /
          Real.sqrt (wDot2 g.χ g.w_arr Vneg Vneg : ℝ))
        (B_S.mulVec (fun p => Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ Vneg p /
          Real.sqrt (wDot2 g.χ g.w_arr Vneg Vneg : ℝ))) ≤ -bt →
      ∀ α : Fin r_neg → ℝ,
        dotProduct (∑ m : Fin r_neg, α m • v_neg m) (B_S.mulVec (∑ m : Fin r_neg, α m • v_neg m)) ≤
          -bt * ∑ m : Fin r_neg, (α m) ^ 2)
    (hep : checkEndpointBD1 g P_arr V0 Vneg (wDot2 g.χ g.w_arr V0 V0) (wDot2 g.χ g.w_arr Vneg Vneg)
      L₀ c_den q_num q_den μ0_num μ0_den ε0_num ε0_den μt_num μt_den εt_num εt_den F2_num F2_den ep = true) :
    let Am := matAOfArr g.χ g.A
    let D_r : ℝ := (ep.base.D_num : ℝ) / (c_den : ℝ)
    let a_r : ℝ := (ep.base.a_num : ℝ) / (c_den : ℝ)
    ∀ {L : ℕ}, Even L → L₀ ≤ L →
      0 < Matrix.trace ((T_mps Am) ^ L) ∧
      Matrix.trace (B_shifted Am D_r a_r * (T_mps Am) ^ (L - 2)) ≤ 0 := by
  intro Am D_r a_r L hL_even hL_ge
  unfold checkEndpointBD1 at hep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hep
  rcases hep with ⟨⟨⟨⟨⟨hbase, hbtd_pos⟩, hbtn_nn⟩, hBVneg_chk⟩, hrayBneg⟩, hpertt⟩
  unfold checkEndpointB at hbase
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbase
  rcases hbase with ⟨⟨⟨⟨⟨hhdr_ep, hCB_chk⟩, hBV0_chk⟩, hrayB0⟩, hnBv0_chk⟩, ⟨hpert0, henv_chk⟩⟩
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
  have hμtd_r : (0 : ℝ) < (μt_den : ℝ) := Int.cast_pos.mpr hμtd_pos
  have hεtd_r : (0 : ℝ) < (εt_den : ℝ) := Int.cast_pos.mpr hεtd_pos
  have hb0d_r : (0 : ℝ) < (ep.base.b0_den : ℝ) := Int.cast_pos.mpr hb0d_pos
  have hb0ed_r : (0 : ℝ) < (ep.base.b0eff_den : ℝ) := Int.cast_pos.mpr hb0ed_pos
  have hbtd_r : (0 : ℝ) < (ep.bt_den : ℝ) := Int.cast_pos.mpr hbtd_pos
  have hnBvd_r : (0 : ℝ) < (ep.base.normBv0_den : ℝ) := Int.cast_pos.mpr hnBvd_pos
  have hF2d_r : (0 : ℝ) < (F2_den : ℝ) := Int.cast_pos.mpr hF2d_pos
  set N0 : ℤ := wDot2 g.χ g.w_arr V0 V0
  set Nneg : ℤ := wDot2 g.χ g.w_arr Vneg Vneg
  have hN0_r : (0 : ℝ) < (N0 : ℝ) := Int.cast_pos.mpr hN0_pos
  have hNneg_r : (0 : ℝ) < (Nneg : ℝ) := Int.cast_pos.mpr hNneg_pos
  let q_r : ℝ := (q_num : ℝ) / (q_den : ℝ)
  let μ0_r : ℝ := (μ0_num : ℝ) / (μ0_den : ℝ)
  let ε0_r : ℝ := (ε0_num : ℝ) / (ε0_den : ℝ)
  let μt_r : ℝ := (μt_num : ℝ) / (μt_den : ℝ)
  let εt_r : ℝ := (εt_num : ℝ) / (εt_den : ℝ)
  let b0_r : ℝ := (ep.base.b0_num : ℝ) / (ep.base.b0_den : ℝ)
  let b0e_r : ℝ := (ep.base.b0eff_num : ℝ) / (ep.base.b0eff_den : ℝ)
  let bt_r : ℝ := (ep.bt_num : ℝ) / (ep.bt_den : ℝ)
  let nBv_r : ℝ := (ep.base.normBv0_num : ℝ) / (ep.base.normBv0_den : ℝ)
  let CB_r : ℝ := (ep.base.CB_num : ℝ) / (ep.base.CB_den : ℝ)
  let F2_r : ℝ := (F2_num : ℝ) / (F2_den : ℝ)
  have hCB_op : ∀ x : Fin g.χ × Fin g.χ → ℝ, |dotProduct x (B_S.mulVec x)| ≤ CB_r * dotProduct x x :=
    simOfW_B_quad_le_of_checkCB hCB_chk P.w P.hw_pos (P.hW_B D_r a_r)
  have hCB_nn : 0 ≤ CB_r := by
    unfold checkCBFactorized at hCB_chk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hCB_chk
    exact div_nonneg (Int.cast_nonneg hCB_chk.1.1.1.2) (Int.cast_pos.mpr hCB_chk.1.1.1.1.2).le
  have hBV0_eq : vecOfMat2 g.χ ep.base.BV0 = (2 * (c_den : ℝ)) • ((B_shifted_symm Am D_r a_r)ᵀ).mulVec (vecOfMat2 g.χ V0) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hBV0_chk p.1 p.2, applyBTransFromPEntry_cast_real hP_chk _ _ _ hc_r.ne']
  have hBVneg_eq : vecOfMat2 g.χ ep.BV_neg = (2 * (c_den : ℝ)) • ((B_shifted_symm Am D_r a_r)ᵀ).mulVec (vecOfMat2 g.χ Vneg) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hBVneg_chk p.1 p.2, applyBTransFromPEntry_cast_real hP_chk _ _ _ hc_r.ne']
  let v0_u : Fin g.χ × Fin g.χ → ℝ := fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ V0 p / Real.sqrt (N0 : ℝ)
  let vneg_u : Fin g.χ × Fin g.χ → ℝ := fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ Vneg p / Real.sqrt (Nneg : ℝ)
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
  have hB_act : ∀ (V BV : Array (Array ℤ)) (N : ℤ),
      vecOfMat2 g.χ BV = (2 * (c_den : ℝ)) • ((B_shifted_symm Am D_r a_r)ᵀ).mulVec (vecOfMat2 g.χ V) →
      B_S.mulVec (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ V p / Real.sqrt (N : ℝ)) =
        fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ BV p / (2 * (c_den : ℝ) * Real.sqrt (N : ℝ)) := by
    intro V BV N hBV; funext p
    have h := congrFun (simOfW_mulVec_of_weighted P.w P.hw_pos (B_shifted_symm Am D_r a_r) (P.hW_B D_r a_r) (vecOfMat2 g.χ V)) p
    have h1 : B_S.mulVec (fun q => Real.sqrt (w2 q) * vecOfMat2 g.χ V q / Real.sqrt (N : ℝ)) p =
        (1 / Real.sqrt (N : ℝ)) * B_S.mulVec (fun q => Real.sqrt (w2 q) * vecOfMat2 g.χ V q) p := by
      have hv : (fun q => Real.sqrt (w2 q) * vecOfMat2 g.χ V q / Real.sqrt (N : ℝ)) =
          (1 / Real.sqrt (N : ℝ)) • fun q => Real.sqrt (w2 q) * vecOfMat2 g.χ V q := by
        funext q; simp [div_eq_mul_inv, mul_comm]
      rw [hv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have h2 : ((B_shifted_symm Am D_r a_r)ᵀ).mulVec (vecOfMat2 g.χ V) p =
        vecOfMat2 g.χ BV p / (2 * (c_den : ℝ)) := by
      have hc0 : (2 * (c_den : ℝ)) ≠ 0 := by positivity
      have := congrFun hBV p; simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [this, mul_div_cancel_left₀ _ hc0]
    rw [h1, h, h2]; ring
  have hB_ray : ∀ (V BV : Array (Array ℤ)) (N : ℤ),
      vecOfMat2 g.χ BV = (2 * (c_den : ℝ)) • ((B_shifted_symm Am D_r a_r)ᵀ).mulVec (vecOfMat2 g.χ V) → 0 < N →
      dotProduct (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ V p / Real.sqrt (N : ℝ))
        (B_S.mulVec (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ V p / Real.sqrt (N : ℝ))) =
        (wDot2 g.χ g.w_arr V BV : ℝ) / (2 * (c_den : ℝ) * (N : ℝ)) := by
    intro V BV N hBV hNp
    have hNr : (0 : ℝ) < (N : ℝ) := Int.cast_pos.mpr hNp
    rw [hB_act V BV N hBV, wDot2_cast_real P V BV]; simp only [dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsn : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNr.le
    have hsn_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNr).ne'
    have hc_ne : (c_den : ℝ) ≠ 0 := hc_r.ne'
    field_simp [hsn_ne, hc_ne]; rw [hsn]; ring
  have hq_pos : 0 < q_r := div_pos (Int.cast_pos.mpr hqn_pos) hqd_r
  have hμ0_gt : q_r < μ0_r := by rw [div_lt_div_iff₀ hqd_r hμ0d_r]; exact_mod_cast hq_lt_μ0
  have hμt_lt : μt_r < -q_r := by
    have h1 : ((μt_num * q_den : ℤ) : ℝ) < ((-(q_num * μt_den) : ℤ) : ℝ) := Int.cast_lt.mpr hμt_lt_nq
    simp only [Int.cast_mul, Int.cast_neg] at h1
    dsimp only [μt_r, q_r]; rw [← neg_div, div_lt_div_iff₀ hμtd_r hqd_r]; linarith
  have hε0_nn : 0 ≤ ε0_r := div_nonneg (Int.cast_nonneg hε0n_nn) hε0d_r.le
  have hεt_nn : 0 ≤ εt_r := div_nonneg (Int.cast_nonneg hεtn_nn) hεtd_r.le
  have hε0_lt : ε0_r < μ0_r - q_r := by
    have h1 : (ε0_num : ℝ) * (μ0_den : ℝ) * (q_den : ℝ) <
        ((μ0_num : ℝ) * (q_den : ℝ) - (q_num : ℝ) * (μ0_den : ℝ)) * (ε0_den : ℝ) := by exact_mod_cast hε0_lt_gap
    dsimp only [ε0_r, μ0_r, q_r]
    rw [div_sub_div _ _ hμ0d_r.ne' hqd_r.ne', div_lt_div_iff₀ hε0d_r (mul_pos hμ0d_r hqd_r)]; linarith
  have hεt_lt : εt_r < (-μt_r) - q_r := by
    have h1 : ((εt_num * μt_den * q_den : ℤ) : ℝ) < (((-(μt_num * q_den) - q_num * μt_den) * εt_den : ℤ) : ℝ) :=
      Int.cast_lt.mpr hεt_lt_gap
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_neg] at h1
    dsimp only [εt_r, μt_r, q_r]
    rw [← neg_div, div_sub_div _ _ hμtd_r.ne' hqd_r.ne', div_lt_div_iff₀ hεtd_r (mul_pos hμtd_r hqd_r)]; linarith
  have hb0_pos : 0 < b0_r := div_pos (Int.cast_pos.mpr hb0n_pos) hb0d_r
  have hb0e_pos : 0 < b0e_r := div_pos (Int.cast_pos.mpr hb0en_pos) hb0ed_r
  have hbt_nn : 0 ≤ bt_r := div_nonneg (Int.cast_nonneg hbtn_nn) hbtd_r.le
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
    rw [show v0_u = fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ V0 p / Real.sqrt (N0 : ℝ) from rfl,
      hB_ray V0 ep.base.BV0 N0 hBV0_eq hN0_pos]
    dsimp only [b0_r]; rw [← neg_div, div_le_div_iff₀ (by positivity) hb0d_r]
    have hc := Int.cast_le (R := ℝ).mpr hrayB0
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at hc; linarith only [hc]
  have hB_vneg_single : dotProduct vneg_u (B_S.mulVec vneg_u) ≤ -bt_r := by
    rw [show vneg_u = fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ Vneg p / Real.sqrt (Nneg : ℝ) from rfl,
      hB_ray Vneg ep.BV_neg Nneg hBVneg_eq hNneg_pos]
    dsimp only [bt_r]; rw [← neg_div, div_le_div_iff₀ (by positivity) hbtd_r]
    have hc := Int.cast_le (R := ℝ).mpr hrayBneg
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at hc; linarith only [hc]
  have hB_vneg : ∀ α : Fin r_neg → ℝ,
      dotProduct (∑ m : Fin r_neg, α m • v_neg m) (B_S.mulVec (∑ m : Fin r_neg, α m • v_neg m)) ≤
        -bt_r * ∑ m : Fin r_neg, (α m) ^ 2 :=
    hB_vneg_lift B_S bt_r rfl hB_vneg_single
  have hBv0_norm : dotProduct (B_S.mulVec v0_u) (B_S.mulVec v0_u) ≤ nBv_r ^ 2 := by
    have hB_norm : dotProduct (B_S.mulVec v0_u) (B_S.mulVec v0_u) =
        (wDot2 g.χ g.w_arr ep.base.BV0 ep.base.BV0 : ℝ) / (4 * (c_den : ℝ) ^ 2 * (N0 : ℝ)) := by
      rw [show v0_u = fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ V0 p / Real.sqrt (N0 : ℝ) from rfl,
        hB_act V0 ep.base.BV0 N0 hBV0_eq, wDot2_cast_real P ep.base.BV0 ep.base.BV0]
      simp only [dotProduct, Finset.sum_div]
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
  have hB_vneg_neg :
      let δ_t := εt_r / ((-μt_r) - εt_r - q_r)
      r_neg = 0 ∨ (1 - δ_t ^ 2) * (-bt_r) + (2 * δ_t + δ_t ^ 2) * CB_r ≤ 0 := by
    right
    have hq_cast := Rat.cast_le (K := ℝ).mpr hpertt
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hq_cast
  have hF2_le : Matrix.trace (S * S) - μ0_r ^ 2 - (r_neg : ℝ) * ((-μt_r) - εt_r) ^ 2 ≤ F2_r := by
    have htr : Matrix.trace (S * S) = (traceT2Int g.χ g.A : ℝ) := by
      rw [traceT2Int_cast_real]; dsimp only [S]
      rw [simOfW_mul w2 hw2_pos, trace_simOfW w2 hw2_pos]
    rw [htr]
    have hq_cast := Rat.cast_le (K := ℝ).mpr hF2_chk
    simpa only [Rat.cast_sub, Rat.cast_neg, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_intCast, Rat.cast_natCast, Rat.cast_ofNat] using hq_cast
  have henv : CB_r * F2_r * q_r ^ (L₀ - 4) ≤ b0e_r * μ0_r ^ (L₀ - 2) := by
    have hq_cast := Rat.cast_le (K := ℝ).mpr henv_chk
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast] using hq_cast
  have hspec := symm_spectral_envelope_even_multi (r_neg := r_neg) (μ_max := μt_r) (ε_tot := εt_r) (b_t := bt_r)
    hS_herm B_S hCB_nn hCB_op hq_pos hμ0_gt hμt_lt
    v0_u hv0_unit (fun _ => μt_r) (fun _ => le_rfl) v_neg hvneg_orth hv0_neg_orth
    hS_def hv0_ray_ge hε0_nn hε0_lt hr0 hB_symm hBv0_norm hnBv_nn hB_v0 hb0_pos hb0e_pos hB_v0_eff
    hεt_nn hεt_lt hrt hbt_nn hB_vneg hB_vneg_neg hL0_4 hF2_nn hF2_le henv hL_even hL_ge
  constructor
  · rw [← trace_simOfW w2 hw2_pos, ← simOfW_pow w2 hw2_pos]; exact hspec.1
  · rw [← trace_B_shifted_symm_eq Am D_r a_r (L - 2), ← trace_simOfW w2 hw2_pos,
      ← simOfW_mul w2 hw2_pos, ← simOfW_pow w2 hw2_pos]
    exact hspec.2

/-! ## Section 6: Master Theorems for `WSymmChordCert1` (`r_neg = 1`) and `WSymmChordCert2J` (`r_neg = 2`) -/

set_option maxHeartbeats 1200000 in
lemma checkChord1Blocks_bound (c : WSymmChordCert1) (P : WSymmGeomProps c.geom)
    (hblks : checkChord1Blocks c = true)
    (hV0_eq : vecOfMat2 c.geom.χ c.V0 =
      vecOfMat2 c.geom.χ (expandOrbVec32 c.geom (k4OrbitList c.geom 1 1) c.blk_0_pp.reps c.v0_blk))
    (hV1_eq : vecOfMat2 c.geom.χ c.V1 =
      vecOfMat2 c.geom.χ (expandOrbVec32 c.geom (k4OrbitList c.geom 1 (-1)) c.blk_0_pm.reps c.v1_blk))
    (hN0_pos : 0 < wDot2 c.geom.χ c.geom.w_arr c.V0 c.V0)
    (hN1_pos : 0 < wDot2 c.geom.χ c.geom.w_arr c.V1 c.V1)
    (hv0_symm : checkVecSymmK4 c.geom 1 1 c.V0 = true)
    (hv1_symm : checkVecSymmK4 c.geom 1 (-1) c.V1 = true)
    (hv0_supp : ∀ p : Fin c.geom.χ × Fin c.geom.χ, P.h p.1 ≠ P.h p.2 →
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 c.geom.χ c.V0 p /
        Real.sqrt (wDot2 c.geom.χ c.geom.w_arr c.V0 c.V0 : ℝ) = 0)
    (hv1_supp : ∀ p : Fin c.geom.χ × Fin c.geom.χ, P.h p.1 ≠ P.h p.2 →
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 c.geom.χ c.V1 p /
        Real.sqrt (wDot2 c.geom.χ c.geom.w_arr c.V1 c.V1 : ℝ) = 0) :
    let g := c.geom
    let S := simOfW (fun p => P.w p.1 * P.w p.2) (T_mps (matAOfArr g.χ g.A))
    let v0_u : Fin g.χ × Fin g.χ → ℝ := fun p =>
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ c.V0 p / Real.sqrt (wDot2 g.χ g.w_arr c.V0 c.V0 : ℝ)
    let v1_u : Fin g.χ × Fin g.χ → ℝ := fun p =>
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ c.V1 p / Real.sqrt (wDot2 g.χ g.w_arr c.V1 c.V1 : ℝ)
    ∀ x : Fin g.χ × Fin g.χ → ℝ,
      |dotProduct x (S.mulVec x) - ((c.μ0_num : ℝ) / (c.μ0_den : ℝ)) * (dotProduct v0_u x) ^ 2 -
        ∑ m : Fin 1, ((c.μ1_num : ℝ) / (c.μ1_den : ℝ)) * (dotProduct ((![v1_u] : Fin 1 → _) m) x) ^ 2| ≤
        ((c.q_num : ℝ) / (c.q_den : ℝ)) * dotProduct x x := by
  intro g S v0_u v1_u x
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero]
  unfold checkChord1Blocks at hblks
  simp only [Bool.and_eq_true] at hblks
  rcases hblks with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcov_0pp, hchol_0pp⟩, ⟨hcov_0pm, hchol_0pm⟩⟩, h0mp⟩, h0mm⟩, h2p⟩, h2m⟩, h4p⟩, h4m⟩, ⟨hcov_6, hpos_6⟩⟩
  let q_r : ℝ := (c.q_num : ℝ) / (c.q_den : ℝ)
  let μ0_r : ℝ := (c.μ0_num : ℝ) / (c.μ0_den : ℝ)
  let μ1_r : ℝ := (c.μ1_num : ℝ) / (c.μ1_den : ℝ)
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
  have hσ2 : ∀ p, (σ p) ^ 2 = 1 := fun p => by dsimp only [σ]; rw [mul_pow, P.hsgn_sq p.1, P.hsgn_sq p.2, one_mul]
  have hσG : ∀ p, σ (G p) = σ p := fun p => by dsimp only [σ, G]; rw [P.hsgn_flip p.1, P.hsgn_flip p.2]; ring
  have hσJ : ∀ p, σ (J p) = σ p := fun p => by dsimp only [σ, J]; rw [P.hsgn_flip p.2, P.hsgn_flip p.1]; ring
  have hv0_eig := vecSymmK4_sound P hv0_symm (Real.sqrt (wDot2 g.χ g.w_arr c.V0 c.V0 : ℝ))
  have hv1_eig := vecSymmK4_sound P hv1_symm (Real.sqrt (wDot2 g.χ g.w_arr c.V1 c.V1 : ℝ))
  let bkt : Fin g.χ × Fin g.χ → Fin 7 := fun p => dhBucket (P.h p.1 - P.h p.2)
  have hS_bkt : ∀ p q, bkt p ≠ bkt q → S p q = 0 := fun p q hne => by
    have hdh : P.h p.1 - P.h p.2 ≠ P.h q.1 - P.h q.2 := fun h => hne (by simp [bkt, h])
    dsimp only [S, simOfW]; rw [Matrix.of_apply, P.hT_u1 p q hdh, zero_mul]
  have hsplit := quad_split_buckets S bkt hS_bkt x
  let xb : Fin 7 → (Fin g.χ × Fin g.χ → ℝ) := fun k p => if bkt p = k then x p else 0
  have hv0_bkt : dotProduct v0_u x = dotProduct v0_u (xb 0) :=
    dotProduct_supported_bucket bkt 0 v0_u x fun p hp => hv0_supp p fun h =>
      hp (by simp [bkt, dhBucket, show P.h p.1 - P.h p.2 = 0 by omega])
  have hv1_bkt : dotProduct v1_u x = dotProduct v1_u (xb 0) :=
    dotProduct_supported_bucket bkt 0 v1_u x fun p hp => hv1_supp p fun h =>
      hp (by simp [bkt, dhBucket, show P.h p.1 - P.h p.2 = 0 by omega])
  have hxb0_s : ∀ p, P.h p.1 ≠ P.h p.2 → xb 0 p = 0 := fun p hne => by
    have hbne : bkt p ≠ 0 := by
      dsimp only [bkt, dhBucket]; split_ifs with h0
      · exfalso; omega
      all_goals decide
    simp [xb, hbne]
  have hb0 : |dotProduct (xb 0) (S.mulVec (xb 0)) - μ0_r * (dotProduct v0_u (xb 0)) ^ 2 -
      μ1_r * (dotProduct v1_u (xb 0)) ^ 2| ≤ q_r * dotProduct (xb 0) (xb 0) := by
    have hSig_sp := quad_split_signed_involution S hS_symm Sig (fun _ => 1) hSig2 (fun _ => by norm_num) (fun _ => rfl)
      (fun p q => by simpa using hS_Sig p q) (xb 0)
    let xP : Fin g.χ × Fin g.χ → ℝ := fun p => (xb 0 p + 1 * xb 0 (Sig p)) / 2
    let xM : Fin g.χ × Fin g.χ → ℝ := fun p => (xb 0 p - 1 * xb 0 (Sig p)) / 2
    have hxP_s : ∀ p, P.h p.1 ≠ P.h p.2 → xP p = 0 := fun p hne => by
      dsimp only [xP, Sig]; rw [hxb0_s p hne, hxb0_s (p.2, p.1) (Ne.symm hne)]; ring
    have hxM_s : ∀ p, P.h p.1 ≠ P.h p.2 → xM p = 0 := fun p hne => by
      dsimp only [xM, Sig]; rw [hxb0_s p hne, hxb0_s (p.2, p.1) (Ne.symm hne)]; ring
    have hxP_Sig : ∀ p, xP (p.2, p.1) = (1 : ℝ) * xP p := fun p => by dsimp only [xP, Sig]; ring
    have hxM_Sig : ∀ p, xM (p.2, p.1) = (-1 : ℝ) * xM p := fun p => by dsimp only [xM, Sig]; ring
    have hG_P := quad_split_signed_involution S hS_symm G σ hG2 hσ2 hσG P.hS_G xP
    have hG_M := quad_split_signed_involution S hS_symm G σ hG2 hσ2 hσG P.hS_G xM
    let xPP : Fin g.χ × Fin g.χ → ℝ := fun p => (xP p + σ p * xP (G p)) / 2
    let xPM : Fin g.χ × Fin g.χ → ℝ := fun p => (xP p - σ p * xP (G p)) / 2
    let xMP : Fin g.χ × Fin g.χ → ℝ := fun p => (xM p + σ p * xM (G p)) / 2
    let xMM : Fin g.χ × Fin g.χ → ℝ := fun p => (xM p - σ p * xM (G p)) / 2
    have hG_pres_h : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 ≠ P.h p.2 → P.h (P.flip p.1) ≠ P.h (P.flip p.2) := fun p hne h => by
      rw [P.hh_flip, P.hh_flip] at h; exact hne (by omega)
    have hSig_G : ∀ (y : Fin g.χ × Fin g.χ → ℝ) (τS : ℝ), (∀ p, y (p.2, p.1) = τS * y p) →
        ∀ (τG : ℝ), (∀ p, ((y p + τG * σ p * y (G p)) / 2) = ((y p + τG * σ p * y (G p)) / 2)) →
        ∀ p, (y (p.2, p.1) + τG * σ (p.2, p.1) * y (G (p.2, p.1))) / 2 =
          τS * ((y p + τG * σ p * y (G p)) / 2) := fun y τS hyS τG _ p => by
      have h1 := hyS p; have h2 := hyS (G p); dsimp only [G, σ] at h2 ⊢; rw [h1, h2]; ring
    have hxPP_s : ∀ p, P.h p.1 ≠ P.h p.2 → xPP p = 0 := fun p h => by dsimp only [xPP]; rw [hxP_s p h, hxP_s (G p) (hG_pres_h p h)]; ring
    have hxPM_s : ∀ p, P.h p.1 ≠ P.h p.2 → xPM p = 0 := fun p h => by dsimp only [xPM]; rw [hxP_s p h, hxP_s (G p) (hG_pres_h p h)]; ring
    have hxMP_s : ∀ p, P.h p.1 ≠ P.h p.2 → xMP p = 0 := fun p h => by dsimp only [xMP]; rw [hxM_s p h, hxM_s (G p) (hG_pres_h p h)]; ring
    have hxMM_s : ∀ p, P.h p.1 ≠ P.h p.2 → xMM p = 0 := fun p h => by dsimp only [xMM]; rw [hxM_s p h, hxM_s (G p) (hG_pres_h p h)]; ring
    have hxPP_S : ∀ p, xPP (p.2, p.1) = ((1 : ℤ) : ℝ) * xPP p := fun p => by simpa [xPP] using hSig_G xP 1 hxP_Sig 1 (fun _ => rfl) p
    have hxPM_S : ∀ p, xPM (p.2, p.1) = ((1 : ℤ) : ℝ) * xPM p := fun p => by simpa [xPM, sub_eq_add_neg, neg_mul] using hSig_G xP 1 hxP_Sig (-1) (fun _ => rfl) p
    have hxMP_S : ∀ p, xMP (p.2, p.1) = ((-1 : ℤ) : ℝ) * xMP p := fun p => by simpa [xMP] using hSig_G xM (-1) hxM_Sig 1 (fun _ => rfl) p
    have hxMM_S : ∀ p, xMM (p.2, p.1) = ((-1 : ℤ) : ℝ) * xMM p := fun p => by simpa [xMM, sub_eq_add_neg, neg_mul] using hSig_G xM (-1) hxM_Sig (-1) (fun _ => rfl) p
    have hxPP_G : ∀ p, xPP (G p) = ((1 : ℤ) : ℝ) * σ p * xPP p := fun p => by
      have h := hG_P.1 p; simp only [Int.cast_one, one_mul]; exact h
    have hxPM_G : ∀ p, xPM (G p) = ((-1 : ℤ) : ℝ) * σ p * xPM p := fun p => by
      have h := hG_P.2.1 p; simp only [Int.cast_neg, Int.cast_one]; dsimp only [xPM] at h ⊢; linarith
    have hxMP_G : ∀ p, xMP (G p) = ((1 : ℤ) : ℝ) * σ p * xMP p := fun p => by
      have h := hG_M.1 p; simp only [Int.cast_one, one_mul]; exact h
    have hxMM_G : ∀ p, xMM (G p) = ((-1 : ℤ) : ℝ) * σ p * xMM p := fun p => by
      have h := hG_M.2.1 p; simp only [Int.cast_neg, Int.cast_one]; dsimp only [xMM] at h ⊢; linarith
    have hv0_proj : dotProduct v0_u (xb 0) = dotProduct v0_u xPP := by
      have h1 := (dotProduct_involution_eig Sig (fun _ => 1) 1 hSig2 (fun _ => by norm_num) (fun _ => rfl)
        v0_u (xb 0) (fun p => by simpa [Sig, v0_u] using hv0_eig.1 p)).1 rfl
      have h2 := (dotProduct_involution_eig G σ 1 hG2 hσ2 hσG
        v0_u xP (fun p => by simpa [G, σ, v0_u] using hv0_eig.2 p)).1 rfl
      exact h1.1.trans h2.1
    have hv1_proj : dotProduct v1_u (xb 0) = dotProduct v1_u xPM := by
      have h1 := (dotProduct_involution_eig Sig (fun _ => 1) 1 hSig2 (fun _ => by norm_num) (fun _ => rfl)
        v1_u (xb 0) (fun p => by simpa [Sig, v1_u] using hv1_eig.1 p)).1 rfl
      have h2 := (dotProduct_involution_eig G σ (-1) hG2 hσ2 hσG
        v1_u xP (fun p => by
          have h := hv1_eig.2 p; simp only [Int.cast_neg, Int.cast_one] at h; dsimp only [G, σ, v1_u]; linarith)).2 rfl
      exact h1.1.trans h2.1
    have h0pp := k4_chol_defl_bound P (Or.inl rfl) (Or.inl rfl) hcov_0pp hchol_0pp c.V0 hV0_eq hN0_pos xPP hxPP_s hxPP_S hxPP_G
    have h0pm := k4_chol_defl_bound P (Or.inl rfl) (Or.inr rfl) hcov_0pm hchol_0pm c.V1 hV1_eq hN1_pos xPM hxPM_s hxPM_S hxPM_G
    have h0mp_b := k4_undefl_bound P (Or.inr rfl) (Or.inl rfl) h0mp xMP hxMP_s hxMP_S hxMP_G
    have h0mm_b := k4_undefl_bound P (Or.inr rfl) (Or.inr rfl) h0mm xMM hxMM_s hxMM_S hxMM_G
    have hsum_S : dotProduct (xb 0) (S.mulVec (xb 0)) =
        dotProduct xPP (S.mulVec xPP) + dotProduct xPM (S.mulVec xPM) +
        dotProduct xMP (S.mulVec xMP) + dotProduct xMM (S.mulVec xMM) := by
      have h1 := hSig_sp.2.2.2; have h2 := hG_P.2.2.2; have h3 := hG_M.2.2.2; linarith
    have hsum_n : dotProduct (xb 0) (xb 0) =
        dotProduct xPP xPP + dotProduct xPM xPM + dotProduct xMP xMP + dotProduct xMM xMM := by
      have h1 := hSig_sp.2.2.1; have h2 := hG_P.2.2.1; have h3 := hG_M.2.2.1; linarith
    rw [hsum_S, hsum_n, hv0_proj, hv1_proj]
    have a1 := abs_le.mp h0pp; have a2 := abs_le.mp h0pm; have a3 := abs_le.mp h0mp_b; have a4 := abs_le.mp h0mm_b
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let eSig : Fin g.χ × Fin g.χ ≃ Fin g.χ × Fin g.χ := ⟨Sig, Sig, hSig2, hSig2⟩
  have hSig_quad : ∀ y : Fin g.χ × Fin g.χ → ℝ,
      dotProduct (fun p => y (Sig p)) (S.mulVec (fun p => y (Sig p))) = dotProduct y (S.mulVec y) := fun y => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc ∑ p, ∑ q, y (Sig p) * (S p q * y (Sig q))
        = ∑ p, ∑ q, y (Sig p) * (S (Sig p) (Sig q) * y (Sig q)) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hS_Sig]
      _ = ∑ p, ∑ q, y p * (S p (Sig q) * y (Sig q)) :=
          Equiv.sum_comp eSig (fun p => ∑ q, y p * (S p (Sig q) * y (Sig q)))
      _ = ∑ p, ∑ q, y p * (S p q * y q) :=
          Finset.sum_congr rfl fun p _ => Equiv.sum_comp eSig (fun q => y p * (S p q * y q))
  have hSig_norm : ∀ y : Fin g.χ × Fin g.χ → ℝ,
      dotProduct (fun p => y (Sig p)) (fun p => y (Sig p)) = dotProduct y y := fun y =>
    Equiv.sum_comp eSig (fun p => y p * y p)
  have hJ_bucket_gen : ∀ (dh : ℤ) (bp bm : UndeflBlockCert),
      checkJUndeflBlock g dh 1 c.q_num c.q_den bp = true →
      checkJUndeflBlock g dh (-1) c.q_num c.q_den bm = true →
      ∀ y : Fin g.χ × Fin g.χ → ℝ, (∀ p, P.h p.1 - P.h p.2 ≠ dh → y p = 0) →
      |dotProduct y (S.mulVec y)| ≤ q_r * dotProduct y y := by
    intro dh bp bm hbp hbm y hys
    have hsp := quad_split_signed_involution S hS_symm J σ hJ2 hσ2 hσJ hS_J y
    let yP : Fin g.χ × Fin g.χ → ℝ := fun p => (y p + σ p * y (J p)) / 2
    let yM : Fin g.χ × Fin g.χ → ℝ := fun p => (y p - σ p * y (J p)) / 2
    have hJ_dh : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 - P.h p.2 ≠ dh → P.h (P.flip p.2) - P.h (P.flip p.1) ≠ dh := fun p hne h => by
      rw [P.hh_flip, P.hh_flip] at h; exact hne (by omega)
    have hyP_s : ∀ p, P.h p.1 - P.h p.2 ≠ dh → yP p = 0 := fun p h => by dsimp only [yP]; rw [hys p h, hys (J p) (hJ_dh p h)]; ring
    have hyM_s : ∀ p, P.h p.1 - P.h p.2 ≠ dh → yM p = 0 := fun p h => by dsimp only [yM]; rw [hys p h, hys (J p) (hJ_dh p h)]; ring
    have hyP_J : ∀ p, yP (J p) = ((1 : ℤ) : ℝ) * σ p * yP p := fun p => by have h := hsp.1 p; simp only [Int.cast_one, one_mul]; exact h
    have hyM_J : ∀ p, yM (J p) = ((-1 : ℤ) : ℝ) * σ p * yM p := fun p => by have h := hsp.2.1 p; simp only [Int.cast_neg, Int.cast_one]; dsimp only [yM] at h ⊢; linarith
    have hP_b := j_undefl_bound P (Or.inl rfl) hbp yP hyP_s hyP_J
    have hM_b := j_undefl_bound P (Or.inr rfl) hbm yM hyM_s hyM_J
    have aP := abs_le.mp hP_b; have aM := abs_le.mp hM_b
    rw [hsp.2.2.2, hsp.2.2.1]; exact abs_le.mpr ⟨by linarith, by linarith⟩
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
      dotProduct (xb 6) (S.mulVec (xb 6)) := by rw [hsplit.2, Fin.sum_univ_seven]
  have hsum7_n : dotProduct x x =
      dotProduct (xb 0) (xb 0) + dotProduct (xb 1) (xb 1) + dotProduct (xb 2) (xb 2) +
      dotProduct (xb 3) (xb 3) + dotProduct (xb 4) (xb 4) + dotProduct (xb 5) (xb 5) +
      dotProduct (xb 6) (xb 6) := by rw [hsplit.1, Fin.sum_univ_seven]
  rw [hsum7_S, hsum7_n, hv0_bkt, hv1_bkt]
  have a0 := abs_le.mp hb0; have a1 := abs_le.mp hb1; have a2 := abs_le.mp hb2
  have a3 := abs_le.mp hb3; have a4 := abs_le.mp hb4; have a5 := abs_le.mp hb5; have a6 := abs_le.mp hb6
  exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 1200000 in
/-- **Master Continuous-Chord Pure-Kernel Variational Theorem (`r_neg = 1` in `0pm`)**! -/
theorem exists_real_cart_rayleigh_of_wSymmChordCert1 (c : WSymmChordCert1)
    (hchk : checkWSymmChordCert1 c = true)
    {a_int a_sl : ℝ}
    (ha0 : a_int + a_sl * ((c.ep0.base.D_num : ℝ) / (c.c_den : ℝ)) = (c.ep0.base.a_num : ℝ) / (c.c_den : ℝ))
    (ha1 : a_int + a_sl * ((c.ep1.base.D_num : ℝ) / (c.c_den : ℝ)) = (c.ep1.base.a_num : ℝ) / (c.c_den : ℝ)) :
    ∀ D : ℝ, ((c.ep0.base.D_num : ℝ) / (c.c_den : ℝ)) ≤ D → D ≤ ((c.ep1.base.D_num : ℝ) / (c.c_den : ℝ)) →
      ∀ {L : ℕ}, Even L → (hL_ge : c.L₀ ≤ L) →
        ∃ ψ : Spin1Cfg L → ℝ, 0 < dotProduct ψ ψ ∧
          dotProduct ψ ((H_spin1 L (by have := checkWSymmChordCert1_L0_ge_4 hchk; omega) D rotI).mulVec ψ) +
            ((a_int + a_sl * D) * (L : ℝ)) * dotProduct ψ ψ ≤ 0 := by
  unfold checkWSymmChordCert1 at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hhdr, hcore⟩, hblks⟩
  unfold checkChord1Header at hhdr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL0_4, hc_pos⟩, hD01_z⟩, hqd_pos⟩, hqn_pos⟩, hμ0d_pos⟩,
    hε0d_pos⟩, hε0n_nn⟩, hμ1d_pos⟩, hε1d_pos⟩, hε1n_nn⟩, hF2d_pos⟩, hF2n_nn⟩,
    hq_lt_μ0⟩, hμ1_lt_nq⟩, hε0_lt_gap⟩, hε1_lt_gap⟩, hgeom_chk⟩
  unfold checkChord1Core at hcore
  simp only [forceInt_eq, Bool.and_eq_true, decide_eq_true_eq] at hcore
  rcases hcore with ⟨⟨⟨⟨⟨hP_chk, hV0_chk⟩, hV1_chk⟩, hTV0_chk⟩, hTV1_chk⟩, hrest⟩
  rcases hrest with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hN0_pos, hN1_pos⟩, hv0_symm⟩, hv1_symm⟩, hrayT0⟩, hres0_chk⟩, hres1_chk⟩, hF2_chk⟩, hep0⟩, hep1⟩
  let g := c.geom
  let P := wSymmGeomProps_of_check hgeom_chk
  let w2 : Fin g.χ × Fin g.χ → ℝ := fun p => P.w p.1 * P.w p.2
  set N0 : ℤ := wDot2 g.χ g.w_arr c.V0 c.V0
  set N1 : ℤ := wDot2 g.χ g.w_arr c.V1 c.V1
  have hV0_eq : vecOfMat2 g.χ c.V0 = vecOfMat2 g.χ (expandOrbVec32 g (k4OrbitList g 1 1) c.blk_0_pp.reps c.v0_blk) := by
    funext p; simp only [vecOfMat2, expandOrbVec32, get2_ofFn]; rw [get2_eq_of_checkEqArr2 hV0_chk p.1 p.2]
  have hV1_eq : vecOfMat2 g.χ c.V1 = vecOfMat2 g.χ (expandOrbVec32 g (k4OrbitList g 1 (-1)) c.blk_0_pm.reps c.v1_blk) := by
    funext p; simp only [vecOfMat2, expandOrbVec32, get2_ofFn]; rw [get2_eq_of_checkEqArr2 hV1_chk p.1 p.2]
  have hTV0_eq : vecOfMat2 g.χ c.TV0 = ((T_mps (matAOfArr g.χ g.A))ᵀ).mulVec (vecOfMat2 g.χ c.V0) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hTV0_chk p.1 p.2, applyTTransEntry_cast_real]
  have hTV1_eq : vecOfMat2 g.χ c.TV1 = ((T_mps (matAOfArr g.χ g.A))ᵀ).mulVec (vecOfMat2 g.χ c.V1) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hTV1_chk p.1 p.2, applyTTransEntry_cast_real]
  have hcov_0pp : checkOrbitCoverage g.χ (k4Pred g 1 1) (k4OrbitList g 1 1) c.blk_0_pp.reps = true := by
    have hb := hblks; unfold checkChord1Blocks at hb; simp only [Bool.and_eq_true] at hb
    rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0pp, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩; exact h0pp
  have hcov_0pm : checkOrbitCoverage g.χ (k4Pred g 1 (-1)) (k4OrbitList g 1 (-1)) c.blk_0_pm.reps = true := by
    have hb := hblks; unfold checkChord1Blocks at hb; simp only [Bool.and_eq_true] at hb
    rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨_, ⟨h0pm, _⟩⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩; exact h0pm
  have hv0_supp := k4_unit_supp P 1 1 c.blk_0_pp.reps c.v0_blk c.V0 N0 hcov_0pp hV0_eq
  have hv1_supp := k4_unit_supp P 1 (-1) c.blk_0_pm.reps c.v1_blk c.V1 N1 hcov_0pm hV1_eq
  have hS_def := checkChord1Blocks_bound c P hblks hV0_eq hV1_eq hN0_pos hN1_pos hv0_symm hv1_symm hv0_supp hv1_supp
  let v0_u : Fin g.χ × Fin g.χ → ℝ := fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ c.V0 p / Real.sqrt (N0 : ℝ)
  let v1_u : Fin g.χ × Fin g.χ → ℝ := fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ c.V1 p / Real.sqrt (N1 : ℝ)
  have hN1_r : (0 : ℝ) < (N1 : ℝ) := Int.cast_pos.mpr hN1_pos
  have hv1_unit : dotProduct v1_u v1_u = 1 := by
    have hdot : dotProduct (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ c.V1 p)
        (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ c.V1 p) = (N1 : ℝ) := (wDot2_cast_real P c.V1 c.V1).symm
    have h1 : dotProduct v1_u v1_u =
        dotProduct (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ c.V1 p)
          (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ c.V1 p) / Real.sqrt (N1 : ℝ) ^ 2 := by
      simp only [dotProduct, v1_u, Finset.sum_div]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [h1, hdot, Real.sq_sqrt hN1_r.le, div_self hN1_r.ne']
  have hv0_eigs := vecSymmK4_sound P hv0_symm (Real.sqrt (N0 : ℝ))
  have hv1_eigs := vecSymmK4_sound P hv1_symm (Real.sqrt (N1 : ℝ))
  have hv0_v1_orth : dotProduct v0_u v1_u = 0 := dotProduct_eq_zero_of_G_opp_eig P v0_u v1_u hv0_eigs.2 hv1_eigs.2
  have hvneg_orth : ∀ m m' : Fin 1, dotProduct ((![v1_u] : Fin 1 → _) m) ((![v1_u] : Fin 1 → _) m') = if m = m' then 1 else 0 := by
    intro m m'; fin_cases m; fin_cases m'; simp [hv1_unit]
  have hv0_neg_orth : ∀ m : Fin 1, dotProduct v0_u ((![v1_u] : Fin 1 → _) m) = 0 := by
    intro m; fin_cases m; exact hv0_v1_orth
  have hrt : (∑ m : Fin 1,
      let S := simOfW w2 (T_mps (matAOfArr g.χ g.A))
      dotProduct (S.mulVec ((![v1_u] : Fin 1 → _) m) - ((c.μ1_num : ℝ) / (c.μ1_den : ℝ)) • ((![v1_u] : Fin 1 → _) m))
        (S.mulVec ((![v1_u] : Fin 1 → _) m) - ((c.μ1_num : ℝ) / (c.μ1_den : ℝ)) • ((![v1_u] : Fin 1 → _) m))) ≤
      ((c.ε1_num : ℝ) / (c.ε1_den : ℝ)) ^ 2 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero]
    let S := simOfW w2 (T_mps (matAOfArr g.χ g.A))
    have hS_act1 : S.mulVec v1_u = fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ c.TV1 p / Real.sqrt (N1 : ℝ) := by
      funext p
      have h := congrFun (simOfW_mulVec_of_weighted P.w P.hw_pos (T_mps (matAOfArr g.χ g.A)) P.hW_T (vecOfMat2 g.χ c.V1)) p
      have h1 : S.mulVec v1_u p = (1 / Real.sqrt (N1 : ℝ)) * S.mulVec (fun q => Real.sqrt (w2 q) * vecOfMat2 g.χ c.V1 q) p := by
        have hv : v1_u = (1 / Real.sqrt (N1 : ℝ)) • fun q => Real.sqrt (w2 q) * vecOfMat2 g.χ c.V1 q := by
          funext q; simp [v1_u, div_eq_mul_inv, mul_comm]
        rw [hv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [h1, h, ← hTV1_eq]; ring
    have hμ1d_r : (0 : ℝ) < (c.μ1_den : ℝ) := Int.cast_pos.mpr hμ1d_pos
    have hε1d_r : (0 : ℝ) < (c.ε1_den : ℝ) := Int.cast_pos.mpr hε1d_pos
    have hS_res1 : dotProduct (S.mulVec v1_u - ((c.μ1_num : ℝ) / (c.μ1_den : ℝ)) • v1_u)
        (S.mulVec v1_u - ((c.μ1_num : ℝ) / (c.μ1_den : ℝ)) • v1_u) =
        (wResSq2 g.χ g.w_arr c.TV1 c.V1 c.μ1_num c.μ1_den : ℝ) / ((N1 : ℝ) * (c.μ1_den : ℝ) ^ 2) := by
      rw [hS_act1, wResSq2_cast_real P c.TV1 c.V1 c.μ1_num c.μ1_den]
      simp only [dotProduct, v1_u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hsn : Real.sqrt (N1 : ℝ) ^ 2 = (N1 : ℝ) := Real.sq_sqrt hN1_r.le
      have hsn_ne : Real.sqrt (N1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN1_r).ne'
      field_simp [hsn_ne, hμ1d_r.ne']; rw [hsn]; ring
    rw [hS_res1, div_pow, div_le_div_iff₀ (mul_pos hN1_r (sq_pos_of_pos hμ1d_r)) (sq_pos_of_pos hε1d_r)]
    have hc := Int.cast_le (R := ℝ).mpr hres1_chk
    simp only [Int.cast_mul] at hc; linarith only [hc]
  have hB_lift : ∀ (ep : EndpointBD1Cert) (B_S : Matrix (Fin g.χ × Fin g.χ) (Fin g.χ × Fin g.χ) ℝ) (bt : ℝ),
      B_S = simOfW w2 (B_shifted_symm (matAOfArr g.χ g.A) ((ep.base.D_num : ℝ) / (c.c_den : ℝ)) ((ep.base.a_num : ℝ) / (c.c_den : ℝ))) →
      dotProduct v1_u (B_S.mulVec v1_u) ≤ -bt →
      ∀ α : Fin 1 → ℝ,
        dotProduct (∑ m : Fin 1, α m • (![v1_u] : Fin 1 → _) m)
          (B_S.mulVec (∑ m : Fin 1, α m • (![v1_u] : Fin 1 → _) m)) ≤ -bt * ∑ m : Fin 1, (α m) ^ 2 := by
    intro ep B_S bt _ hB1 α
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero,
      Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hsq : 0 ≤ (α 0) ^ 2 := sq_nonneg (α 0)
    nlinarith
  have hF2_chk' : (traceT2Int g.χ g.A : ℚ) - ((c.μ0_num : ℚ) / (c.μ0_den : ℚ)) ^ 2 -
      ((1 : ℕ) : ℚ) * ((-((c.μ1_num : ℚ) / (c.μ1_den : ℚ))) - (c.ε1_num : ℚ) / (c.ε1_den : ℚ)) ^ 2 ≤
      (c.F2_num : ℚ) / (c.F2_den : ℚ) := by simpa using hF2_chk
  have hD01 : (c.ep0.base.D_num : ℝ) / (c.c_den : ℝ) < (c.ep1.base.D_num : ℝ) / (c.c_den : ℝ) :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr hD01_z) (Int.cast_pos.mpr hc_pos)
  intro D hD0 hD1 L hL_even hL_ge
  have hL3 : 3 ≤ L := by omega
  have h0 := endpoint_trace_defl_generic (L₀ := c.L₀) (r_neg := 1) P (by omega) ![v1_u]
    hL0_4 hc_pos hqd_pos hqn_pos hμ0d_pos hε0d_pos hε0n_nn hμ1d_pos hε1d_pos hε1n_nn hF2d_pos hF2n_nn
    hq_lt_μ0 hμ1_lt_nq hε0_lt_gap hε1_lt_gap hP_chk hN0_pos hN1_pos hTV0_eq hrayT0 hres0_chk hF2_chk'
    hvneg_orth hv0_neg_orth hS_def hrt (hB_lift c.ep0) hep0 hL_even hL_ge
  have h1 := endpoint_trace_defl_generic (L₀ := c.L₀) (r_neg := 1) P (by omega) ![v1_u]
    hL0_4 hc_pos hqd_pos hqn_pos hμ0d_pos hε0d_pos hε0n_nn hμ1d_pos hε1d_pos hε1n_nn hF2d_pos hF2n_nn
    hq_lt_μ0 hμ1_lt_nq hε0_lt_gap hε1_lt_gap hP_chk hN0_pos hN1_pos hTV0_eq hrayT0 hres0_chk hF2_chk'
    hvneg_orth hv0_neg_orth hS_def hrt (hB_lift c.ep1) hep1 hL_even hL_ge
  exact exists_real_cart_rayleigh_of_mps_two_endpoints hL3 (matAOfArr g.χ g.A) hD01 ha0 ha1 h0.1 h0.2 h1.2 D hD0 hD1

set_option maxHeartbeats 1200000 in
lemma checkChord2JBlocks_bound (c : WSymmChordCert2J) (P : WSymmGeomProps c.geom)
    (hblks : checkChord2JBlocks c = true)
    (hV0_eq : vecOfMat2 c.geom.χ c.V0 =
      vecOfMat2 c.geom.χ (expandOrbVec32 c.geom (k4OrbitList c.geom 1 1) c.blk_0_pp.reps c.v0_blk))
    (hV2_eq : vecOfMat2 c.geom.χ c.V2 =
      vecOfMat2 c.geom.χ (expandOrbVec32 c.geom (jOrbitList c.geom (-1)) c.blk_2_m.reps c.v2_blk))
    (hN0_pos : 0 < wDot2 c.geom.χ c.geom.w_arr c.V0 c.V0)
    (hN2_pos : 0 < wDot2 c.geom.χ c.geom.w_arr c.V2 c.V2)
    (hv0_symm : checkVecSymmK4 c.geom 1 1 c.V0 = true)
    (hv2_symm : checkVecSymmJ c.geom (-1) c.V2 = true)
    (hv0_supp : ∀ p : Fin c.geom.χ × Fin c.geom.χ, P.h p.1 ≠ P.h p.2 →
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 c.geom.χ c.V0 p /
        Real.sqrt (wDot2 c.geom.χ c.geom.w_arr c.V0 c.V0 : ℝ) = 0)
    (hv2_supp : ∀ p : Fin c.geom.χ × Fin c.geom.χ, P.h p.1 - P.h p.2 ≠ 1 →
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 c.geom.χ c.V2 p /
        Real.sqrt (wDot2 c.geom.χ c.geom.w_arr c.V2 c.V2 : ℝ) = 0) :
    let g := c.geom
    let S := simOfW (fun p => P.w p.1 * P.w p.2) (T_mps (matAOfArr g.χ g.A))
    let v0_u : Fin g.χ × Fin g.χ → ℝ := fun p =>
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ c.V0 p / Real.sqrt (wDot2 g.χ g.w_arr c.V0 c.V0 : ℝ)
    let v2_u : Fin g.χ × Fin g.χ → ℝ := fun p =>
      Real.sqrt (P.w p.1 * P.w p.2) * vecOfMat2 g.χ c.V2 p / Real.sqrt (wDot2 g.χ g.w_arr c.V2 c.V2 : ℝ)
    let v3_u : Fin g.χ × Fin g.χ → ℝ := fun p => v2_u (p.2, p.1)
    ∀ x : Fin g.χ × Fin g.χ → ℝ,
      |dotProduct x (S.mulVec x) - ((c.μ0_num : ℝ) / (c.μ0_den : ℝ)) * (dotProduct v0_u x) ^ 2 -
        ∑ m : Fin 2, ((c.μ2_num : ℝ) / (c.μ2_den : ℝ)) * (dotProduct ((![v2_u, v3_u] : Fin 2 → _) m) x) ^ 2| ≤
        ((c.q_num : ℝ) / (c.q_den : ℝ)) * dotProduct x x := by
  intro g S v0_u v2_u v3_u x
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  unfold checkChord2JBlocks at hblks
  simp only [Bool.and_eq_true] at hblks
  rcases hblks with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcov_0pp, hchol_0pp⟩, h0pm⟩, h0mp⟩, h0mm⟩, h2p⟩, ⟨hcov_2m, hchol_2m⟩⟩, h4p⟩, h4m⟩, ⟨hcov_6, hpos_6⟩⟩
  let q_r : ℝ := (c.q_num : ℝ) / (c.q_den : ℝ)
  let μ0_r : ℝ := (c.μ0_num : ℝ) / (c.μ0_den : ℝ)
  let μ2_r : ℝ := (c.μ2_num : ℝ) / (c.μ2_den : ℝ)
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
  have hσ2 : ∀ p, (σ p) ^ 2 = 1 := fun p => by dsimp only [σ]; rw [mul_pow, P.hsgn_sq p.1, P.hsgn_sq p.2, one_mul]
  have hσG : ∀ p, σ (G p) = σ p := fun p => by dsimp only [σ, G]; rw [P.hsgn_flip p.1, P.hsgn_flip p.2]; ring
  have hσJ : ∀ p, σ (J p) = σ p := fun p => by dsimp only [σ, J]; rw [P.hsgn_flip p.2, P.hsgn_flip p.1]; ring
  have hv0_eig := vecSymmK4_sound P hv0_symm (Real.sqrt (wDot2 g.χ g.w_arr c.V0 c.V0 : ℝ))
  have hv2_eig := vecSymmJ_sound P hv2_symm (Real.sqrt (wDot2 g.χ g.w_arr c.V2 c.V2 : ℝ))
  let bkt : Fin g.χ × Fin g.χ → Fin 7 := fun p => dhBucket (P.h p.1 - P.h p.2)
  have hS_bkt : ∀ p q, bkt p ≠ bkt q → S p q = 0 := fun p q hne => by
    have hdh : P.h p.1 - P.h p.2 ≠ P.h q.1 - P.h q.2 := fun h => hne (by simp [bkt, h])
    dsimp only [S, simOfW]; rw [Matrix.of_apply, P.hT_u1 p q hdh, zero_mul]
  have hsplit := quad_split_buckets S bkt hS_bkt x
  let xb : Fin 7 → (Fin g.χ × Fin g.χ → ℝ) := fun k p => if bkt p = k then x p else 0
  have hv0_bkt : dotProduct v0_u x = dotProduct v0_u (xb 0) :=
    dotProduct_supported_bucket bkt 0 v0_u x fun p hp => hv0_supp p fun h =>
      hp (by simp [bkt, dhBucket, show P.h p.1 - P.h p.2 = 0 by omega])
  have hv2_bkt : dotProduct v2_u x = dotProduct v2_u (xb 1) :=
    dotProduct_supported_bucket bkt 1 v2_u x fun p hp => hv2_supp p fun h =>
      hp (by simp [bkt, dhBucket, h])
  have hv3_supp : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 - P.h p.2 ≠ -1 → v3_u p = 0 := fun p hne =>
    hv2_supp (p.2, p.1) (by dsimp only; omega)
  have hv3_bkt : dotProduct v3_u x = dotProduct v3_u (xb 2) :=
    dotProduct_supported_bucket bkt 2 v3_u x fun p hp => hv3_supp p fun h =>
      hp (by simp [bkt, dhBucket, h])
  -- Bucket 0: `0pp` deflated by `v0_u`, others undeflated
  have hxb0_s : ∀ p, P.h p.1 ≠ P.h p.2 → xb 0 p = 0 := fun p hne => by
    have hbne : bkt p ≠ 0 := by
      dsimp only [bkt, dhBucket]; split_ifs with h0
      · exfalso; omega
      all_goals decide
    simp [xb, hbne]
  have hb0 : |dotProduct (xb 0) (S.mulVec (xb 0)) - μ0_r * (dotProduct v0_u (xb 0)) ^ 2| ≤
      q_r * dotProduct (xb 0) (xb 0) := by
    have hSig_sp := quad_split_signed_involution S hS_symm Sig (fun _ => 1) hSig2 (fun _ => by norm_num) (fun _ => rfl)
      (fun p q => by simpa using hS_Sig p q) (xb 0)
    let xP : Fin g.χ × Fin g.χ → ℝ := fun p => (xb 0 p + 1 * xb 0 (Sig p)) / 2
    let xM : Fin g.χ × Fin g.χ → ℝ := fun p => (xb 0 p - 1 * xb 0 (Sig p)) / 2
    have hxP_s : ∀ p, P.h p.1 ≠ P.h p.2 → xP p = 0 := fun p hne => by
      dsimp only [xP, Sig]; rw [hxb0_s p hne, hxb0_s (p.2, p.1) (Ne.symm hne)]; ring
    have hxM_s : ∀ p, P.h p.1 ≠ P.h p.2 → xM p = 0 := fun p hne => by
      dsimp only [xM, Sig]; rw [hxb0_s p hne, hxb0_s (p.2, p.1) (Ne.symm hne)]; ring
    have hxP_Sig : ∀ p, xP (p.2, p.1) = (1 : ℝ) * xP p := fun p => by dsimp only [xP, Sig]; ring
    have hxM_Sig : ∀ p, xM (p.2, p.1) = (-1 : ℝ) * xM p := fun p => by dsimp only [xM, Sig]; ring
    have hG_P := quad_split_signed_involution S hS_symm G σ hG2 hσ2 hσG P.hS_G xP
    have hG_M := quad_split_signed_involution S hS_symm G σ hG2 hσ2 hσG P.hS_G xM
    let xPP : Fin g.χ × Fin g.χ → ℝ := fun p => (xP p + σ p * xP (G p)) / 2
    let xPM : Fin g.χ × Fin g.χ → ℝ := fun p => (xP p - σ p * xP (G p)) / 2
    let xMP : Fin g.χ × Fin g.χ → ℝ := fun p => (xM p + σ p * xM (G p)) / 2
    let xMM : Fin g.χ × Fin g.χ → ℝ := fun p => (xM p - σ p * xM (G p)) / 2
    have hG_pres_h : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 ≠ P.h p.2 → P.h (P.flip p.1) ≠ P.h (P.flip p.2) := fun p hne h => by
      rw [P.hh_flip, P.hh_flip] at h; exact hne (by omega)
    have hSig_G : ∀ (y : Fin g.χ × Fin g.χ → ℝ) (τS : ℝ), (∀ p, y (p.2, p.1) = τS * y p) →
        ∀ (τG : ℝ), (∀ p, ((y p + τG * σ p * y (G p)) / 2) = ((y p + τG * σ p * y (G p)) / 2)) →
        ∀ p, (y (p.2, p.1) + τG * σ (p.2, p.1) * y (G (p.2, p.1))) / 2 =
          τS * ((y p + τG * σ p * y (G p)) / 2) := fun y τS hyS τG _ p => by
      have h1 := hyS p; have h2 := hyS (G p); dsimp only [G, σ] at h2 ⊢; rw [h1, h2]; ring
    have hxPP_s : ∀ p, P.h p.1 ≠ P.h p.2 → xPP p = 0 := fun p h => by dsimp only [xPP]; rw [hxP_s p h, hxP_s (G p) (hG_pres_h p h)]; ring
    have hxPM_s : ∀ p, P.h p.1 ≠ P.h p.2 → xPM p = 0 := fun p h => by dsimp only [xPM]; rw [hxP_s p h, hxP_s (G p) (hG_pres_h p h)]; ring
    have hxMP_s : ∀ p, P.h p.1 ≠ P.h p.2 → xMP p = 0 := fun p h => by dsimp only [xMP]; rw [hxM_s p h, hxM_s (G p) (hG_pres_h p h)]; ring
    have hxMM_s : ∀ p, P.h p.1 ≠ P.h p.2 → xMM p = 0 := fun p h => by dsimp only [xMM]; rw [hxM_s p h, hxM_s (G p) (hG_pres_h p h)]; ring
    have hxPP_S : ∀ p, xPP (p.2, p.1) = ((1 : ℤ) : ℝ) * xPP p := fun p => by simpa [xPP] using hSig_G xP 1 hxP_Sig 1 (fun _ => rfl) p
    have hxPM_S : ∀ p, xPM (p.2, p.1) = ((1 : ℤ) : ℝ) * xPM p := fun p => by simpa [xPM, sub_eq_add_neg, neg_mul] using hSig_G xP 1 hxP_Sig (-1) (fun _ => rfl) p
    have hxMP_S : ∀ p, xMP (p.2, p.1) = ((-1 : ℤ) : ℝ) * xMP p := fun p => by simpa [xMP] using hSig_G xM (-1) hxM_Sig 1 (fun _ => rfl) p
    have hxMM_S : ∀ p, xMM (p.2, p.1) = ((-1 : ℤ) : ℝ) * xMM p := fun p => by simpa [xMM, sub_eq_add_neg, neg_mul] using hSig_G xM (-1) hxM_Sig (-1) (fun _ => rfl) p
    have hxPP_G : ∀ p, xPP (G p) = ((1 : ℤ) : ℝ) * σ p * xPP p := fun p => by have h := hG_P.1 p; simp only [Int.cast_one, one_mul]; exact h
    have hxPM_G : ∀ p, xPM (G p) = ((-1 : ℤ) : ℝ) * σ p * xPM p := fun p => by have h := hG_P.2.1 p; simp only [Int.cast_neg, Int.cast_one]; dsimp only [xPM] at h ⊢; linarith
    have hxMP_G : ∀ p, xMP (G p) = ((1 : ℤ) : ℝ) * σ p * xMP p := fun p => by have h := hG_M.1 p; simp only [Int.cast_one, one_mul]; exact h
    have hxMM_G : ∀ p, xMM (G p) = ((-1 : ℤ) : ℝ) * σ p * xMM p := fun p => by have h := hG_M.2.1 p; simp only [Int.cast_neg, Int.cast_one]; dsimp only [xMM] at h ⊢; linarith
    have hv0_proj : dotProduct v0_u (xb 0) = dotProduct v0_u xPP := by
      have h1 := (dotProduct_involution_eig Sig (fun _ => 1) 1 hSig2 (fun _ => by norm_num) (fun _ => rfl)
        v0_u (xb 0) (fun p => by simpa [Sig, v0_u] using hv0_eig.1 p)).1 rfl
      have h2 := (dotProduct_involution_eig G σ 1 hG2 hσ2 hσG
        v0_u xP (fun p => by simpa [G, σ, v0_u] using hv0_eig.2 p)).1 rfl
      exact h1.1.trans h2.1
    have h0pp := k4_chol_defl_bound P (Or.inl rfl) (Or.inl rfl) hcov_0pp hchol_0pp c.V0 hV0_eq hN0_pos xPP hxPP_s hxPP_S hxPP_G
    have h0pm_b := k4_undefl_bound P (Or.inl rfl) (Or.inr rfl) h0pm xPM hxPM_s hxPM_S hxPM_G
    have h0mp_b := k4_undefl_bound P (Or.inr rfl) (Or.inl rfl) h0mp xMP hxMP_s hxMP_S hxMP_G
    have h0mm_b := k4_undefl_bound P (Or.inr rfl) (Or.inr rfl) h0mm xMM hxMM_s hxMM_S hxMM_G
    have hsum_S : dotProduct (xb 0) (S.mulVec (xb 0)) =
        dotProduct xPP (S.mulVec xPP) + dotProduct xPM (S.mulVec xPM) +
        dotProduct xMP (S.mulVec xMP) + dotProduct xMM (S.mulVec xMM) := by
      have h1 := hSig_sp.2.2.2; have h2 := hG_P.2.2.2; have h3 := hG_M.2.2.2; linarith
    have hsum_n : dotProduct (xb 0) (xb 0) =
        dotProduct xPP xPP + dotProduct xPM xPM + dotProduct xMP xMP + dotProduct xMM xMM := by
      have h1 := hSig_sp.2.2.1; have h2 := hG_P.2.2.1; have h3 := hG_M.2.2.1; linarith
    rw [hsum_S, hsum_n, hv0_proj]
    have a1 := abs_le.mp h0pp; have a2 := abs_le.mp h0pm_b; have a3 := abs_le.mp h0mp_b; have a4 := abs_le.mp h0mm_b
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let eSig : Fin g.χ × Fin g.χ ≃ Fin g.χ × Fin g.χ := ⟨Sig, Sig, hSig2, hSig2⟩
  have hSig_quad : ∀ y : Fin g.χ × Fin g.χ → ℝ,
      dotProduct (fun p => y (Sig p)) (S.mulVec (fun p => y (Sig p))) = dotProduct y (S.mulVec y) := fun y => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc ∑ p, ∑ q, y (Sig p) * (S p q * y (Sig q))
        = ∑ p, ∑ q, y (Sig p) * (S (Sig p) (Sig q) * y (Sig q)) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hS_Sig]
      _ = ∑ p, ∑ q, y p * (S p (Sig q) * y (Sig q)) :=
          Equiv.sum_comp eSig (fun p => ∑ q, y p * (S p (Sig q) * y (Sig q)))
      _ = ∑ p, ∑ q, y p * (S p q * y q) :=
          Finset.sum_congr rfl fun p _ => Equiv.sum_comp eSig (fun q => y p * (S p q * y q))
  have hSig_norm : ∀ y : Fin g.χ × Fin g.χ → ℝ,
      dotProduct (fun p => y (Sig p)) (fun p => y (Sig p)) = dotProduct y y := fun y =>
    Equiv.sum_comp eSig (fun p => y p * y p)
  -- Buckets 1 & 2 (`Δh = ±1`): `2p` undeflated, `2m` deflated by `v2_u` (and `v3_u` via `Sig`)!
  have hJ1_defl : ∀ y : Fin g.χ × Fin g.χ → ℝ, (∀ p, P.h p.1 - P.h p.2 ≠ 1 → y p = 0) →
      |dotProduct y (S.mulVec y) - μ2_r * (dotProduct v2_u y) ^ 2| ≤ q_r * dotProduct y y := by
    intro y hys
    have hsp := quad_split_signed_involution S hS_symm J σ hJ2 hσ2 hσJ hS_J y
    let yP : Fin g.χ × Fin g.χ → ℝ := fun p => (y p + σ p * y (J p)) / 2
    let yM : Fin g.χ × Fin g.χ → ℝ := fun p => (y p - σ p * y (J p)) / 2
    have hJ_dh : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 - P.h p.2 ≠ 1 → P.h (P.flip p.2) - P.h (P.flip p.1) ≠ 1 := fun p hne h => by
      rw [P.hh_flip, P.hh_flip] at h; exact hne (by omega)
    have hyP_s : ∀ p, P.h p.1 - P.h p.2 ≠ 1 → yP p = 0 := fun p h => by dsimp only [yP]; rw [hys p h, hys (J p) (hJ_dh p h)]; ring
    have hyM_s : ∀ p, P.h p.1 - P.h p.2 ≠ 1 → yM p = 0 := fun p h => by dsimp only [yM]; rw [hys p h, hys (J p) (hJ_dh p h)]; ring
    have hyP_J : ∀ p, yP (J p) = ((1 : ℤ) : ℝ) * σ p * yP p := fun p => by have h := hsp.1 p; simp only [Int.cast_one, one_mul]; exact h
    have hyM_J : ∀ p, yM (J p) = ((-1 : ℤ) : ℝ) * σ p * yM p := fun p => by have h := hsp.2.1 p; simp only [Int.cast_neg, Int.cast_one]; dsimp only [yM] at h ⊢; linarith
    have hv2_proj : dotProduct v2_u y = dotProduct v2_u yM := by
      have h1 := (dotProduct_involution_eig J σ (-1) hJ2 hσ2 hσJ v2_u y fun p => by
        have h := hv2_eig p; simp only [Int.cast_neg, Int.cast_one] at h; dsimp only [J, σ, v2_u]; linarith).2 rfl
      exact h1.1
    have hP_b := j_undefl_bound P (Or.inl rfl) h2p yP hyP_s hyP_J
    have hM_b := j_chol_defl_bound P (dh := 1) (Or.inr rfl) hcov_2m hchol_2m c.V2 hV2_eq hN2_pos yM hyM_s hyM_J
    have aP := abs_le.mp hP_b; have aM := abs_le.mp hM_b
    rw [hsp.2.2.2, hsp.2.2.1, hv2_proj]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb1 : |dotProduct (xb 1) (S.mulVec (xb 1)) - μ2_r * (dotProduct v2_u (xb 1)) ^ 2| ≤
      q_r * dotProduct (xb 1) (xb 1) :=
    hJ1_defl (xb 1) fun p hne => by
      have hbne : bkt p ≠ 1 := by dsimp only [bkt, dhBucket]; split_ifs <;> first | omega | decide
      simp [xb, hbne]
  have hb2 : |dotProduct (xb 2) (S.mulVec (xb 2)) - μ2_r * (dotProduct v3_u (xb 2)) ^ 2| ≤
      q_r * dotProduct (xb 2) (xb 2) := by
    let z : Fin g.χ × Fin g.χ → ℝ := fun p => xb 2 (Sig p)
    have hz_s : ∀ p, P.h p.1 - P.h p.2 ≠ 1 → z p = 0 := fun p hne => by
      have hbne : bkt (Sig p) ≠ 2 := by dsimp only [bkt, Sig, dhBucket]; split_ifs <;> first | omega | decide
      simp [z, xb, hbne]
    have hv3_dot : dotProduct v3_u (xb 2) = dotProduct v2_u z := by
      simpa only [dotProduct, v3_u, z, eSig, Equiv.coe_fn_mk, Sig] using
        Equiv.sum_comp eSig (fun p => v2_u p * xb 2 (Sig p))
    rw [← hSig_quad (xb 2), ← hSig_norm (xb 2), hv3_dot]
    exact hJ1_defl z hz_s
  have hJ_bucket_gen : ∀ (dh : ℤ) (bp bm : UndeflBlockCert),
      checkJUndeflBlock g dh 1 c.q_num c.q_den bp = true →
      checkJUndeflBlock g dh (-1) c.q_num c.q_den bm = true →
      ∀ y : Fin g.χ × Fin g.χ → ℝ, (∀ p, P.h p.1 - P.h p.2 ≠ dh → y p = 0) →
      |dotProduct y (S.mulVec y)| ≤ q_r * dotProduct y y := by
    intro dh bp bm hbp hbm y hys
    have hsp := quad_split_signed_involution S hS_symm J σ hJ2 hσ2 hσJ hS_J y
    let yP : Fin g.χ × Fin g.χ → ℝ := fun p => (y p + σ p * y (J p)) / 2
    let yM : Fin g.χ × Fin g.χ → ℝ := fun p => (y p - σ p * y (J p)) / 2
    have hJ_dh : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 - P.h p.2 ≠ dh → P.h (P.flip p.2) - P.h (P.flip p.1) ≠ dh := fun p hne h => by
      rw [P.hh_flip, P.hh_flip] at h; exact hne (by omega)
    have hyP_s : ∀ p, P.h p.1 - P.h p.2 ≠ dh → yP p = 0 := fun p h => by dsimp only [yP]; rw [hys p h, hys (J p) (hJ_dh p h)]; ring
    have hyM_s : ∀ p, P.h p.1 - P.h p.2 ≠ dh → yM p = 0 := fun p h => by dsimp only [yM]; rw [hys p h, hys (J p) (hJ_dh p h)]; ring
    have hyP_J : ∀ p, yP (J p) = ((1 : ℤ) : ℝ) * σ p * yP p := fun p => by have h := hsp.1 p; simp only [Int.cast_one, one_mul]; exact h
    have hyM_J : ∀ p, yM (J p) = ((-1 : ℤ) : ℝ) * σ p * yM p := fun p => by have h := hsp.2.1 p; simp only [Int.cast_neg, Int.cast_one]; dsimp only [yM] at h ⊢; linarith
    have hP_b := j_undefl_bound P (Or.inl rfl) hbp yP hyP_s hyP_J
    have hM_b := j_undefl_bound P (Or.inr rfl) hbm yM hyM_s hyM_J
    have aP := abs_le.mp hP_b; have aM := abs_le.mp hM_b
    rw [hsp.2.2.2, hsp.2.2.1]; exact abs_le.mpr ⟨by linarith, by linarith⟩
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
      dotProduct (xb 6) (S.mulVec (xb 6)) := by rw [hsplit.2, Fin.sum_univ_seven]
  have hsum7_n : dotProduct x x =
      dotProduct (xb 0) (xb 0) + dotProduct (xb 1) (xb 1) + dotProduct (xb 2) (xb 2) +
      dotProduct (xb 3) (xb 3) + dotProduct (xb 4) (xb 4) + dotProduct (xb 5) (xb 5) +
      dotProduct (xb 6) (xb 6) := by rw [hsplit.1, Fin.sum_univ_seven]
  rw [hsum7_S, hsum7_n, hv0_bkt, hv2_bkt, hv3_bkt]
  have a0 := abs_le.mp hb0; have a1 := abs_le.mp hb1; have a2 := abs_le.mp hb2
  have a3 := abs_le.mp hb3; have a4 := abs_le.mp hb4; have a5 := abs_le.mp hb5; have a6 := abs_le.mp hb6
  exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 1200000 in
/-- **Master Continuous-Chord Pure-Kernel Variational Theorem (`r_neg = 2` conjugate `J`-pair in `2m`)**! -/
theorem exists_real_cart_rayleigh_of_wSymmChordCert2J (c : WSymmChordCert2J)
    (hchk : checkWSymmChordCert2J c = true)
    {a_int a_sl : ℝ}
    (ha0 : a_int + a_sl * ((c.ep0.base.D_num : ℝ) / (c.c_den : ℝ)) = (c.ep0.base.a_num : ℝ) / (c.c_den : ℝ))
    (ha1 : a_int + a_sl * ((c.ep1.base.D_num : ℝ) / (c.c_den : ℝ)) = (c.ep1.base.a_num : ℝ) / (c.c_den : ℝ)) :
    ∀ D : ℝ, ((c.ep0.base.D_num : ℝ) / (c.c_den : ℝ)) ≤ D → D ≤ ((c.ep1.base.D_num : ℝ) / (c.c_den : ℝ)) →
      ∀ {L : ℕ}, Even L → (hL_ge : c.L₀ ≤ L) →
        ∃ ψ : Spin1Cfg L → ℝ, 0 < dotProduct ψ ψ ∧
          dotProduct ψ ((H_spin1 L (by have := checkWSymmChordCert2J_L0_ge_4 hchk; omega) D rotI).mulVec ψ) +
            ((a_int + a_sl * D) * (L : ℝ)) * dotProduct ψ ψ ≤ 0 := by
  unfold checkWSymmChordCert2J at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hhdr, hcore⟩, hblks⟩
  unfold checkChord2JHeader at hhdr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL0_4, hc_pos⟩, hD01_z⟩, hqd_pos⟩, hqn_pos⟩, hμ0d_pos⟩,
    hε0d_pos⟩, hε0n_nn⟩, hμ2d_pos⟩, hεtd_pos⟩, hεtn_nn⟩, hF2d_pos⟩, hF2n_nn⟩,
    hq_lt_μ0⟩, hμ2_lt_nq⟩, hε0_lt_gap⟩, hεt_lt_gap⟩, hgeom_chk⟩
  unfold checkChord2JCore at hcore
  simp only [forceInt_eq, Bool.and_eq_true, decide_eq_true_eq] at hcore
  rcases hcore with ⟨⟨⟨⟨⟨hP_chk, hV0_chk⟩, hV2_chk⟩, hTV0_chk⟩, hTV2_chk⟩, hrest⟩
  rcases hrest with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hN0_pos, hN2_pos⟩, hv0_symm⟩, hv2_symm⟩, hrayT0⟩, hres0_chk⟩, hres2_chk⟩, hF2_chk⟩, hep0⟩, hep1⟩
  let g := c.geom
  let P := wSymmGeomProps_of_check hgeom_chk
  let w2 : Fin g.χ × Fin g.χ → ℝ := fun p => P.w p.1 * P.w p.2
  set N0 : ℤ := wDot2 g.χ g.w_arr c.V0 c.V0
  set N2 : ℤ := wDot2 g.χ g.w_arr c.V2 c.V2
  have hV0_eq : vecOfMat2 g.χ c.V0 = vecOfMat2 g.χ (expandOrbVec32 g (k4OrbitList g 1 1) c.blk_0_pp.reps c.v0_blk) := by
    funext p; simp only [vecOfMat2, expandOrbVec32, get2_ofFn]; rw [get2_eq_of_checkEqArr2 hV0_chk p.1 p.2]
  have hV2_eq : vecOfMat2 g.χ c.V2 = vecOfMat2 g.χ (expandOrbVec32 g (jOrbitList g (-1)) c.blk_2_m.reps c.v2_blk) := by
    funext p; simp only [vecOfMat2, expandOrbVec32, get2_ofFn]; rw [get2_eq_of_checkEqArr2 hV2_chk p.1 p.2]
  have hTV0_eq : vecOfMat2 g.χ c.TV0 = ((T_mps (matAOfArr g.χ g.A))ᵀ).mulVec (vecOfMat2 g.χ c.V0) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hTV0_chk p.1 p.2, applyTTransEntry_cast_real]
  have hTV2_eq : vecOfMat2 g.χ c.TV2 = ((T_mps (matAOfArr g.χ g.A))ᵀ).mulVec (vecOfMat2 g.χ c.V2) := by
    funext p; simp only [vecOfMat2]; rw [get2_eq_of_checkEqArr2 hTV2_chk p.1 p.2, applyTTransEntry_cast_real]
  have hcov_0pp : checkOrbitCoverage g.χ (k4Pred g 1 1) (k4OrbitList g 1 1) c.blk_0_pp.reps = true := by
    have hb := hblks; unfold checkChord2JBlocks at hb; simp only [Bool.and_eq_true] at hb
    rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0pp, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩; exact h0pp
  have hcov_2m : checkOrbitCoverage g.χ (jPredC g 1 (-1)) (jOrbitList g (-1)) c.blk_2_m.reps = true := by
    have hb := hblks; unfold checkChord2JBlocks at hb; simp only [Bool.and_eq_true] at hb
    rcases hb with ⟨⟨⟨⟨_, ⟨h2m, _⟩⟩, _⟩, _⟩, _⟩; exact h2m
  have hv0_supp := k4_unit_supp P 1 1 c.blk_0_pp.reps c.v0_blk c.V0 N0 hcov_0pp hV0_eq
  have hv2_supp := j1_unit_supp P (-1) c.blk_2_m.reps c.v2_blk c.V2 N2 hcov_2m hV2_eq
  have hS_def := checkChord2JBlocks_bound c P hblks hV0_eq hV2_eq hN0_pos hN2_pos hv0_symm hv2_symm hv0_supp hv2_supp
  let v0_u : Fin g.χ × Fin g.χ → ℝ := fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ c.V0 p / Real.sqrt (N0 : ℝ)
  let v2_u : Fin g.χ × Fin g.χ → ℝ := fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ c.V2 p / Real.sqrt (N2 : ℝ)
  let v3_u : Fin g.χ × Fin g.χ → ℝ := fun p => v2_u (p.2, p.1)
  have hv3_supp : ∀ p : Fin g.χ × Fin g.χ, P.h p.1 - P.h p.2 ≠ -1 → v3_u p = 0 := fun p hne =>
    hv2_supp (p.2, p.1) (by dsimp only; omega)
  have hN2_r : (0 : ℝ) < (N2 : ℝ) := Int.cast_pos.mpr hN2_pos
  have hv2_unit : dotProduct v2_u v2_u = 1 := by
    have hdot : dotProduct (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ c.V2 p)
        (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ c.V2 p) = (N2 : ℝ) := (wDot2_cast_real P c.V2 c.V2).symm
    have h1 : dotProduct v2_u v2_u =
        dotProduct (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ c.V2 p)
          (fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ c.V2 p) / Real.sqrt (N2 : ℝ) ^ 2 := by
      simp only [dotProduct, v2_u, Finset.sum_div]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [h1, hdot, Real.sq_sqrt hN2_r.le, div_self hN2_r.ne']
  let eSig : Fin g.χ × Fin g.χ ≃ Fin g.χ × Fin g.χ := ⟨fun p => (p.2, p.1), fun p => (p.2, p.1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  have hv3_unit : dotProduct v3_u v3_u = 1 := by
    have : dotProduct v3_u v3_u = dotProduct v2_u v2_u := Equiv.sum_comp eSig (fun p => v2_u p * v2_u p)
    rw [this, hv2_unit]
  have hdot_disj : ∀ (u v : Fin g.χ × Fin g.χ → ℝ) (d1 d2 : ℤ), d1 ≠ d2 →
      (∀ p, P.h p.1 - P.h p.2 ≠ d1 → u p = 0) → (∀ p, P.h p.1 - P.h p.2 ≠ d2 → v p = 0) →
      dotProduct u v = 0 := fun u v d1 d2 hne hu hv => by
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : P.h p.1 - P.h p.2 = d1
    · rw [hv p (by omega), mul_zero]
    · rw [hu p hp, zero_mul]
  have hv0_s' : ∀ p, P.h p.1 - P.h p.2 ≠ 0 → v0_u p = 0 := fun p hp => hv0_supp p (by omega)
  have hvneg_orth : ∀ m m' : Fin 2, dotProduct ((![v2_u, v3_u] : Fin 2 → _) m) ((![v2_u, v3_u] : Fin 2 → _) m') =
      if m = m' then 1 else 0 := by
    intro m m'; fin_cases m <;> fin_cases m' <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, ↓reduceIte]
    · exact hv2_unit
    · exact hdot_disj v2_u v3_u 1 (-1) (by decide) hv2_supp hv3_supp
    · exact hdot_disj v3_u v2_u (-1) 1 (by decide) hv3_supp hv2_supp
    · exact hv3_unit
  have hv0_neg_orth : ∀ m : Fin 2, dotProduct v0_u ((![v2_u, v3_u] : Fin 2 → _) m) = 0 := by
    intro m; fin_cases m
    · exact hdot_disj v0_u v2_u 0 1 (by decide) hv0_s' hv2_supp
    · exact hdot_disj v0_u v3_u 0 (-1) (by decide) hv0_s' hv3_supp
  have hS_Sig_r : ∀ p q, simOfW w2 (T_mps (matAOfArr g.χ g.A)) p q =
      simOfW w2 (T_mps (matAOfArr g.χ g.A)) (p.2, p.1) (q.2, q.1) := fun p q => by
    dsimp only [simOfW, w2]; rw [Matrix.of_apply, Matrix.of_apply, (T_and_B_sigma_inv _ 0 0 p q).1, mul_comm (P.w p.2), mul_comm (P.w q.2)]
  have hrt : (∑ m : Fin 2,
      let S := simOfW w2 (T_mps (matAOfArr g.χ g.A))
      dotProduct (S.mulVec ((![v2_u, v3_u] : Fin 2 → _) m) - ((c.μ2_num : ℝ) / (c.μ2_den : ℝ)) • ((![v2_u, v3_u] : Fin 2 → _) m))
        (S.mulVec ((![v2_u, v3_u] : Fin 2 → _) m) - ((c.μ2_num : ℝ) / (c.μ2_den : ℝ)) • ((![v2_u, v3_u] : Fin 2 → _) m))) ≤
      ((c.εt_num : ℝ) / (c.εt_den : ℝ)) ^ 2 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    let S := simOfW w2 (T_mps (matAOfArr g.χ g.A))
    have hres3 : dotProduct (S.mulVec v3_u - ((c.μ2_num : ℝ) / (c.μ2_den : ℝ)) • v3_u)
        (S.mulVec v3_u - ((c.μ2_num : ℝ) / (c.μ2_den : ℝ)) • v3_u) =
        dotProduct (S.mulVec v2_u - ((c.μ2_num : ℝ) / (c.μ2_den : ℝ)) • v2_u)
        (S.mulVec v2_u - ((c.μ2_num : ℝ) / (c.μ2_den : ℝ)) • v2_u) :=
      sigma_inv_res_eq S hS_Sig_r _ v2_u
    rw [hres3]
    have hS_act2 : S.mulVec v2_u = fun p => Real.sqrt (w2 p) * vecOfMat2 g.χ c.TV2 p / Real.sqrt (N2 : ℝ) := by
      funext p
      have h := congrFun (simOfW_mulVec_of_weighted P.w P.hw_pos (T_mps (matAOfArr g.χ g.A)) P.hW_T (vecOfMat2 g.χ c.V2)) p
      have h1 : S.mulVec v2_u p = (1 / Real.sqrt (N2 : ℝ)) * S.mulVec (fun q => Real.sqrt (w2 q) * vecOfMat2 g.χ c.V2 q) p := by
        have hv : v2_u = (1 / Real.sqrt (N2 : ℝ)) • fun q => Real.sqrt (w2 q) * vecOfMat2 g.χ c.V2 q := by
          funext q; simp [v2_u, div_eq_mul_inv, mul_comm]
        rw [hv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [h1, h, ← hTV2_eq]; ring
    have hμ2d_r : (0 : ℝ) < (c.μ2_den : ℝ) := Int.cast_pos.mpr hμ2d_pos
    have hεtd_r : (0 : ℝ) < (c.εt_den : ℝ) := Int.cast_pos.mpr hεtd_pos
    have hS_res2 : dotProduct (S.mulVec v2_u - ((c.μ2_num : ℝ) / (c.μ2_den : ℝ)) • v2_u)
        (S.mulVec v2_u - ((c.μ2_num : ℝ) / (c.μ2_den : ℝ)) • v2_u) =
        (wResSq2 g.χ g.w_arr c.TV2 c.V2 c.μ2_num c.μ2_den : ℝ) / ((N2 : ℝ) * (c.μ2_den : ℝ) ^ 2) := by
      rw [hS_act2, wResSq2_cast_real P c.TV2 c.V2 c.μ2_num c.μ2_den]
      simp only [dotProduct, v2_u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hsn : Real.sqrt (N2 : ℝ) ^ 2 = (N2 : ℝ) := Real.sq_sqrt hN2_r.le
      have hsn_ne : Real.sqrt (N2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN2_r).ne'
      field_simp [hsn_ne, hμ2d_r.ne']; rw [hsn]; ring
    rw [hS_res2, ← two_mul, mul_div_assoc', div_pow,
      div_le_div_iff₀ (mul_pos hN2_r (sq_pos_of_pos hμ2d_r)) (sq_pos_of_pos hεtd_r)]
    have hc := Int.cast_le (R := ℝ).mpr hres2_chk
    simp only [Int.cast_mul, Int.cast_ofNat] at hc; linarith only [hc]
  have hB_lift : ∀ (ep : EndpointBD1Cert) (B_S : Matrix (Fin g.χ × Fin g.χ) (Fin g.χ × Fin g.χ) ℝ) (bt : ℝ),
      B_S = simOfW w2 (B_shifted_symm (matAOfArr g.χ g.A) ((ep.base.D_num : ℝ) / (c.c_den : ℝ)) ((ep.base.a_num : ℝ) / (c.c_den : ℝ))) →
      dotProduct v2_u (B_S.mulVec v2_u) ≤ -bt →
      ∀ α : Fin 2 → ℝ,
        dotProduct (∑ m : Fin 2, α m • (![v2_u, v3_u] : Fin 2 → _) m)
          (B_S.mulVec (∑ m : Fin 2, α m • (![v2_u, v3_u] : Fin 2 → _) m)) ≤ -bt * ∑ m : Fin 2, (α m) ^ 2 := by
    intro ep B_S bt hBeq hB2 α
    have hB_Sig_r : ∀ p q, B_S p q = B_S (p.2, p.1) (q.2, q.1) := fun p q => by
      rw [hBeq]; dsimp only [simOfW, w2]
      rw [Matrix.of_apply, Matrix.of_apply, (T_and_B_sigma_inv _ _ _ p q).2, mul_comm (P.w p.2), mul_comm (P.w q.2)]
    have hB_v3 : dotProduct v3_u (B_S.mulVec v3_u) = dotProduct v2_u (B_S.mulVec v2_u) :=
      sigma_inv_quad_eq B_S hB_Sig_r v2_u
    have hB_u1_r : ∀ p q, P.h p.1 - P.h p.2 ≠ P.h q.1 - P.h q.2 → B_S p q = 0 := fun p q hdh => by
      rw [hBeq]; dsimp only [simOfW]; rw [Matrix.of_apply, P.hB_u1 _ _ p q hdh, zero_mul]
    have hB23 : dotProduct v2_u (B_S.mulVec v3_u) = 0 := by
      simp only [dotProduct, Matrix.mulVec]; refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : P.h p.1 - P.h p.2 = 1
      · suffices h0 : ∑ q, B_S p q * v3_u q = 0 by rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hq : P.h q.1 - P.h q.2 = -1
        · rw [hB_u1_r p q (by omega), zero_mul]
        · rw [hv3_supp q hq, mul_zero]
      · dsimp only [v2_u]; rw [hv2_supp p hp, zero_mul]
    have hB32 : dotProduct v3_u (B_S.mulVec v2_u) = 0 := by
      simp only [dotProduct, Matrix.mulVec]; refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : P.h p.1 - P.h p.2 = -1
      · suffices h0 : ∑ q, B_S p q * v2_u q = 0 by rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hq : P.h q.1 - P.h q.2 = 1
        · rw [hB_u1_r p q (by omega), zero_mul]
        · dsimp only [v2_u]; rw [hv2_supp q hq, mul_zero]
      · rw [hv3_supp p hp, zero_mul]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hB23, hB32, hB_v3, mul_zero, add_zero, zero_add]
    have hsq0 : 0 ≤ (α 0) ^ 2 := sq_nonneg (α 0)
    have hsq1 : 0 ≤ (α 1) ^ 2 := sq_nonneg (α 1)
    nlinarith
  have hF2_chk' : (traceT2Int g.χ g.A : ℚ) - ((c.μ0_num : ℚ) / (c.μ0_den : ℚ)) ^ 2 -
      ((2 : ℕ) : ℚ) * ((-((c.μ2_num : ℚ) / (c.μ2_den : ℚ))) - (c.εt_num : ℚ) / (c.εt_den : ℚ)) ^ 2 ≤
      (c.F2_num : ℚ) / (c.F2_den : ℚ) := by simpa using hF2_chk
  have hD01 : (c.ep0.base.D_num : ℝ) / (c.c_den : ℝ) < (c.ep1.base.D_num : ℝ) / (c.c_den : ℝ) :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr hD01_z) (Int.cast_pos.mpr hc_pos)
  intro D hD0 hD1 L hL_even hL_ge
  have hL3 : 3 ≤ L := by omega
  have h0 := endpoint_trace_defl_generic (L₀ := c.L₀) (r_neg := 2) P (by omega) ![v2_u, v3_u]
    hL0_4 hc_pos hqd_pos hqn_pos hμ0d_pos hε0d_pos hε0n_nn hμ2d_pos hεtd_pos hεtn_nn hF2d_pos hF2n_nn
    hq_lt_μ0 hμ2_lt_nq hε0_lt_gap hεt_lt_gap hP_chk hN0_pos hN2_pos hTV0_eq hrayT0 hres0_chk hF2_chk'
    hvneg_orth hv0_neg_orth hS_def hrt (hB_lift c.ep0) hep0 hL_even hL_ge
  have h1 := endpoint_trace_defl_generic (L₀ := c.L₀) (r_neg := 2) P (by omega) ![v2_u, v3_u]
    hL0_4 hc_pos hqd_pos hqn_pos hμ0d_pos hε0d_pos hε0n_nn hμ2d_pos hεtd_pos hεtn_nn hF2d_pos hF2n_nn
    hq_lt_μ0 hμ2_lt_nq hε0_lt_gap hεt_lt_gap hP_chk hN0_pos hN2_pos hTV0_eq hrayT0 hres0_chk hF2_chk'
    hvneg_orth hv0_neg_orth hS_def hrt (hB_lift c.ep1) hep1 hL_even hL_ge
  exact exists_real_cart_rayleigh_of_mps_two_endpoints hL3 (matAOfArr g.χ g.A) hD01 ha0 ha1 h0.1 h0.2 h1.2 D hD0 hD1

end HaldaneMacroBand.MPSChordCertDefl
