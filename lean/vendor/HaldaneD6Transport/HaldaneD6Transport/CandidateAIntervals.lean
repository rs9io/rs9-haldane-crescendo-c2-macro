import HaldaneD6Transport.SharpenedTransport
import PurityBootstrap.CandidateA.Certificate
import Mathlib.Tactic

/-!
# Candidate A (`D_* = 1/4`) Sharpened Continuous-Interval Haldane Gap Theorems (`RS9-1420`)

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
Date: 1 December 2026

Instantiates the end-to-end Sharpened Purity Transport theorems (`HaldaneD6Transport.SharpenedTransport`)
on the concrete `3^L × 3^L` physical spin-1 Hamiltonian `H_spin1` around `D_* = 1/4`, using **ONLY**
the archived Candidate A finite center inputs (88 thermal trace enclosures for `n = 4..14` at
`b = 31/2, 23` and a single `L = 112` variational trial vector `ψ`):

1. **4-Round Sharpened Interval (`|D - 1/4| ≤ 4 × 10⁻⁶`, 40× wider than `Spin1Interval.lean`'s 4-round `10⁻⁷`)**:
   unique ground state and uniform spectral gap `γ_L > Real.log 20 / 368 ≈ 0.00814058` for every
   `D ∈ [249996/10^6, 250004/10^6]` and every even ring `L ≥ 896`.
2. **5-Round Sharpened Interval (`|D - 1/4| ≤ 10⁻⁵`, 10× wider than `Spin1Interval.lean`'s 5-round `10⁻⁶`)**:
   unique ground state and uniform spectral gap `γ_L > Real.log 20 / 736 ≈ 0.00407029` for every
   `D ∈ [249990/10^6, 250010/10^6]` and every even ring `L ≥ 1792`.
3. **6-Round Sharpened Interval (`|D - 1/4| ≤ 1.7 × 10⁻⁵`, 17× wider than `Spin1Interval.lean`'s `10⁻⁶`)**:
   unique ground state and uniform spectral gap `γ_L > Real.log 20 / 1472 ≈ 0.00203514` for every
   `D ∈ [249983/10^6, 250017/10^6]` and every even ring `L ≥ 3584`.

All three theorems are exported in BOTH eigenvalue form and `charpoly.roots` form, with zero `sorry`,
zero `native_decide`, and strictly standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace HaldaneD6Transport.CandidateAIntervals

open scoped BigOperators Matrix
open Matrix PurityBootstrap PurityBootstrap.ExactCertificates PurityBootstrap.MomentInit
open PurityBootstrap.CandidateA PurityBootstrap.Spin1Hamiltonian PurityBootstrap.Spin1Transfer
open PurityBootstrap.Spin1PhysicalGap PurityBootstrap.Spin1Interval
open HaldaneD6Transport.MatrixCalculus HaldaneD6Transport.SharpenedTransport

/-! ## Section 1: Pure-Kernel Rational Witnesses (`decide +kernel`) -/

/-- Exact rational `√(-log(1 - caP0))` upper witness at `D_* = 1/4`. -/
def caSqrtWitness : ℚ := 359963538049 / 1000000000000

/-- 4-round upward-rounded bootstrap chain for `|D - 1/4| ≤ 4 × 10⁻⁶` (`L ≥ 896`, `b_fin = 368`). -/
def caSharp4Chain : List (ℚ × ℚ) :=
  [ (1231637 / 10000000, 1214517 / 10000000),
    (1154220 / 10000000, 1079479 / 10000000),
    ( 935894 / 10000000,  746600 / 10000000),
    ( 497299 / 10000000,  262195 / 10000000),
    (  94148 / 10000000,   20866 / 10000000) ]

/-- 5-round upward-rounded bootstrap chain for `|D - 1/4| ≤ 10⁻⁵` (`L ≥ 1792`, `b_fin = 736`). -/
def caSharp5Chain : List (ℚ × ℚ) :=
  [ (1256300 / 10000000, 1231649 / 10000000),
    (1209015 / 10000000, 1149792 / 10000000),
    (1067595 / 10000000,  921511 / 10000000),
    ( 724061 / 10000000,  474388 / 10000000),
    ( 242195 / 10000000,   83770 / 10000000),
    (  17482 / 10000000,    1758 / 10000000) ]

/-- 6-round upward-rounded bootstrap chain for `|D - 1/4| ≤ 1.7 × 10⁻⁵` (`L ≥ 3584`, `b_fin = 1472`). -/
def caSharp6Chain : List (ℚ × ℚ) :=
  [ (1285314 / 10000000, 1251910 / 10000000),
    (1275944 / 10000000, 1239046 / 10000000),
    (1248627 / 10000000, 1194370 / 10000000),
    (1165556 / 10000000, 1057182 / 10000000),
    ( 936317 / 10000000,  720401 / 10000000),
    ( 486038 / 10000000,  243364 / 10000000),
    (  87571 / 10000000,   17875 / 10000000) ]

theorem ca_sharp4_seed_exact :
    checkSharpSeed 56 23 caP0 caRelTail caSqrtWitness (4 / 1000000)
      (1231637 / 10000000) (1214517 / 10000000) = true := by
  decide +kernel

theorem ca_sharp5_seed_exact :
    checkSharpSeed 56 23 caP0 caRelTail caSqrtWitness (10 / 1000000)
      (1256300 / 10000000) (1231649 / 10000000) = true := by
  decide +kernel

theorem ca_sharp6_seed_exact :
    checkSharpSeed 56 23 caP0 caRelTail caSqrtWitness (17 / 1000000)
      (1285314 / 10000000) (1251910 / 10000000) = true := by
  decide +kernel

theorem ca_sharp4_chain_exact : checkBootstrapChain caSharp4Chain = true := by decide +kernel
theorem ca_sharp5_chain_exact : checkBootstrapChain caSharp5Chain = true := by decide +kernel
theorem ca_sharp6_chain_exact : checkBootstrapChain caSharp6Chain = true := by decide +kernel

/-! ## Section 2: Exact Center Spatial Seed & Excited-Tail Extraction at `D_* = 1/4` -/

/-- Any nonzero trial vector `ψ` with `⟨ψ, (H_spin1 + a n I) ψ⟩ ≤ 0` certifies that the
ascending ground eigenvalue `ascEigs hH 0` of `H_spin1_shifted` is `≤ 0`. -/
lemma spin1_ascEigs_ground_le_zero_of_rayleigh {n : ℕ} (hn : 3 ≤ n) (D a : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ)
    (ψ : Spin1Cfg n → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n hn D g).mulVec ψ) + (a * (n : ℝ)) * dotProduct ψ ψ ≤ 0) :
    let hH := H_spin1_shifted_isHermitian n hn D a g
    let k0 : Fin (Fintype.card (Spin1Cfg n)) := ⟨0, Fintype.card_pos⟩
    ascEigs hH k0 ≤ 0 := by
  intro hH k0
  let u : EuclideanSpace ℝ (Spin1Cfg n) := WithLp.toLp 2 ψ
  have hshift : dotProduct u.ofLp ((H_spin1_shifted n hn D a g) *ᵥ u.ofLp) =
      dotProduct ψ ((H_spin1 n hn D g).mulVec ψ) + (a * (n : ℝ)) * dotProduct ψ ψ := by
    dsimp [u, H_spin1_shifted]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  have hmin : ascEigs hH k0 * dotProduct u.ofLp u.ofLp ≤
      dotProduct u.ofLp ((H_spin1_shifted n hn D a g) *ᵥ u.ofLp) := by
    rw [ascBasis_quad_eq hH u, ascBasis_norm_sq_eq hH u, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (ascEigs_mono hH (Fin.zero_le k)) (sq_nonneg _)
  have hu_pos : 0 < dotProduct u.ofLp u.ofLp := hψ_nz
  nlinarith

/-- Polymorphic ground-state partition-function lower bound: if `ascEigs hA 0 ≤ 0` and `b > 0`,
then `1 ≤ matZ A b`. Keeping `ι` polymorphic prevents Lean from ever unfolding `Spin1Cfg 112`. -/
lemma matZ_ge_one_of_ascEigs_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {b : ℝ} (hb : 0 < b)
    (h0 : ascEigs hA ⟨0, Fintype.card_pos⟩ ≤ 0) :
    (1 : ℝ) ≤ PurityBootstrap.MatrixTools.matZ A hA b := by
  rw [matZ_eq_sum_ascEigs hA]
  have h1 : (1 : ℝ) ≤ Real.exp (-b * ascEigs hA ⟨0, Fintype.card_pos⟩) :=
    Real.one_le_exp (by nlinarith)
  exact h1.trans (Finset.single_le_sum (f := fun k => Real.exp (-b * ascEigs hA k))
    (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ _))

/-- Congruence helper for `Z_spin1` along `m = n` without unfolding concrete `Spin1Cfg`. -/
lemma Z_spin1_congr_n {m n : ℕ} (hmn : m = n) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (D a : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    Z_spin1 m hm D a g b = Z_spin1 n hn D a g b := by
  subst hmn; rfl

/-- Congruence helper for the ascending excited-state tail along `m = n` without unfolding concrete `Spin1Cfg`. -/
lemma rel_tail_congr_n {m n : ℕ} (hmn : m = n) (hm : 3 ≤ m) (hn : 3 ≤ n) (D a b R : ℝ)
    (h : let hH := H_spin1_shifted_isHermitian m hm D a rotI
         let k0 : Fin (Fintype.card (Spin1Cfg m)) := ⟨0, Fintype.card_pos⟩
         ∑ k ∈ Finset.univ.erase k0, Real.exp (-b * (ascEigs hH k - ascEigs hH k0)) ≤ R) :
    let hH := H_spin1_shifted_isHermitian n hn D a rotI
    let k0 : Fin (Fintype.card (Spin1Cfg n)) := ⟨0, Fintype.card_pos⟩
    ∑ k ∈ Finset.univ.erase k0, Real.exp (-b * (ascEigs hH k - ascEigs hH k0)) ≤ R := by
  subst hmn; exact h

/-- Extracts BOTH the center spatial defect `1 - S(56, 23; 1/4) ≤ caP0` AND the exact center
excited-state tail `∑_{k ≠ 0} exp(-23 (ascEigs k - ascEigs 0)) ≤ caRelTail` at `L = 112`
directly from the archived Candidate A 88 trace boxes and `L = 112` trial vector. -/
theorem ca_center_seed56_and_tail
    (h155_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotI (31 / 2) - ((caRawQuad caTable155 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h155_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotZ (31 / 2) - ((caRawQuad caTable155 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h155_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotX (31 / 2) - ((caRawQuad caTable155 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h155_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotF (31 / 2) - ((caRawQuad caTable155 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    (h23_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotI 23 - ((caRawQuad caTable23 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h23_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotZ 23 - ((caRawQuad caTable23 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h23_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotX 23 - ((caRawQuad caTable23 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h23_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotF 23 - ((caRawQuad caTable23 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (1 / 4) rotI).mulVec ψ) +
      (caShift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0) :
    (1 - (spin1SpectralSystem (1 / 4) caShift).toPuritySystem1D.S 56 (23 : ℝ) ≤ (caP0 : ℝ)) ∧
    (let hH0 := H_spin1_shifted_isHermitian 112 (by omega) (1 / 4) caShift rotI
     let k0 : Fin (Fintype.card (Spin1Cfg 112)) := ⟨0, Fintype.card_pos⟩
     ∑ k ∈ Finset.univ.erase k0,
       Real.exp (-(23 : ℝ) * (ascEigs hH0 k - ascEigs hH0 k0)) ≤ (caRelTail : ℝ)) := by
  let sys0 := spin1SpectralSystem (1 / 4) caShift
  rcases spin1_D4_sector_moments (1 / 4) caShift (b := 31 / 2) (by norm_num) with
    ⟨lam155, hsumm155, h155I_eq, h155Z_eq, h155X_eq, h155F_eq⟩
  rcases spin1_D4_sector_moments (1 / 4) caShift (b := 23) (by norm_num) with
    ⟨lam23, hsumm23, h23I_eq, h23Z_eq, h23X_eq, h23F_eq⟩
  rcases exists_eig_le_of_rayleigh (by omega) (1 / 4) caShift rotI ψ hψ_nz hψ_le with ⟨kt, hkt⟩
  have htrial : ∃ k : Fin (sys0.d 112), sys0.E 112 k + sys0.a * (112 : ℝ) ≤ 0 := by
    have h112_cast : (112 : ℝ) = (n_trial : ℝ) := by rw [hn_trial]; norm_num
    rw [h112_cast, ← hn_trial]
    refine ⟨Fintype.equivFin (Spin1Cfg n_trial) kt, ?_⟩
    simpa [sys0, spin1SpectralSystem, show 3 ≤ n_trial by omega] using hkt
  have hS56 : 1 - sys0.toPuritySystem1D.S 56 (23 : ℝ) ≤ (caP0 : ℝ) :=
    (candidate_a_seed896_from_raw_table sys0 lam155 lam23 hsumm155 hsumm23
      (fun n hn h4 => by rw [spin1SpectralSystem_Z_eq _ _ hn h4 (by norm_num)]; exact h155I_eq n h4)
      (fun n hn h4 => by rw [spin1SpectralSystem_Z_eq _ _ hn h4 (by norm_num)]; exact h23I_eq n h4)
      (fun n h4 h14 => by rw [← h155I_eq n h4]; exact h155_I n h4 h14)
      (fun n h4 h14 => by rw [← h155Z_eq n h4]; exact h155_Z n h4 h14)
      (fun n h4 h14 => by rw [← h155X_eq n h4]; exact h155_X n h4 h14)
      (fun n h4 h14 => by rw [← h155F_eq n h4]; exact h155_F n h4 h14)
      (fun n h4 h14 => by rw [← h23I_eq n h4]; exact h23_I n h4 h14)
      (fun n h4 h14 => by rw [← h23Z_eq n h4]; exact h23_Z n h4 h14)
      (fun n h4 h14 => by rw [← h23X_eq n h4]; exact h23_X n h4 h14)
      (fun n h4 h14 => by rw [← h23F_eq n h4]; exact h23_F n h4 h14)
      htrial).1.1
  refine ⟨hS56, ?_⟩
  -- Keep `n_trial` abstract throughout all `Fin (Fintype.card (Spin1Cfg n_trial))` steps so Lean never unfolds `3^112`!
  let hH0 := H_spin1_shifted_isHermitian n_trial (by omega) (1 / 4) caShift rotI
  let k0 : Fin (Fintype.card (Spin1Cfg n_trial)) := ⟨0, Fintype.card_pos⟩
  have hE0_le : ascEigs hH0 k0 ≤ 0 :=
    spin1_ascEigs_ground_le_zero_of_rayleigh (by omega) (1 / 4) caShift rotI ψ hψ_nz hψ_le
  have hZ112_ge1 : (1 : ℝ) ≤ Z_spin1 112 (by omega) (1 / 4) caShift rotI (31 / 2) := by
    rw [← Z_spin1_congr_n hn_trial (by omega) (by omega), Z_spin1_eq_matZ_shifted]
    exact matZ_ge_one_of_ascEigs_le hH0 (by norm_num) hE0_le
  have hpows := ca_pows14_exact
  have hinit := ca_initial_bounds_exact
  have hr155 := ca_rays155_exact
  have hmom155 : ∀ s : Fin 4, ∀ n : ℕ, 4 ≤ n → n ≤ 14 →
      |(∑' i, lam155 s i ^ n) - (caMoment caTable155 s n : ℝ)| ≤ (caSectorEps s : ℝ) := by
    intro s n h4 h14
    have hI := h155_I n h4 h14; rw [h155I_eq n h4] at hI; replace hI := abs_le.mp hI
    have hZ := h155_Z n h4 h14; rw [h155Z_eq n h4] at hZ; replace hZ := abs_le.mp hZ
    have hX := h155_X n h4 h14; rw [h155X_eq n h4] at hX; replace hX := abs_le.mp hX
    have hF := h155_F n h4 h14; rw [h155F_eq n h4] at hF; replace hF := abs_le.mp hF
    fin_cases s <;> (dsimp [caMoment, caSectorEps]; push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have hcap_from_rays : ∀ (s : Fin 4) (rayP rayN : ℤ × ℚ × List ℤ) (c14 : ℚ),
      rayP.1 = 1 → rayN.1 = -1 →
      checkRay14 caTable155 s rayP = true → checkRay14 caTable155 s rayN = true →
      (max rayP.2.1 rayN.2.1) ^ 14 ≤ c14 →
      ∀ i, |lam155 s i| ^ 14 ≤ (c14 : ℝ) := fun s rayP rayN c14 hsp hsn hcp hcn hle i => by
    have hP := polynomial_filter14_ray_tsum (lam155 s) caTable155 s rayP hcp (hsumm155 s) (hmom155 s) i
    have hN := polynomial_filter14_ray_tsum (lam155 s) caTable155 s rayN hcn (hsumm155 s) (hmom155 s) i
    rw [hsp] at hP; rw [hsn] at hN; push_cast at hP hN
    have habs : |lam155 s i| ≤ ((max rayP.2.1 rayN.2.1 : ℚ) : ℝ) := by
      push_cast; rw [abs_le]
      exact ⟨by linarith [le_max_right (rayP.2.1 : ℝ) (rayN.2.1 : ℝ)],
             by linarith [le_max_left (rayP.2.1 : ℝ) (rayN.2.1 : ℝ)]⟩
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 14).trans (by exact_mod_cast hle)
  have hcap0 := hcap_from_rays 0 _ _ caCap155_14_0 rfl rfl hr155.1 hr155.2.1 hpows.2.2.1
  have hcap1 := hcap_from_rays 1 _ _ caCap155_14_1 rfl rfl hr155.2.2.1 hr155.2.2.2.1 hpows.2.2.2.1
  have hcap2 := hcap_from_rays 2 _ _ caCap155_14_2 rfl rfl hr155.2.2.2.2.1 hr155.2.2.2.2.2.1 hpows.2.2.2.2.1
  have hcap3 := hcap_from_rays 3 _ _ caCap155_14_3 rfl rfl hr155.2.2.2.2.2.2.1 hr155.2.2.2.2.2.2.2 hpows.2.2.2.2.2.1
  have hpow14 : ∀ x : ℝ, x ^ 14 = |x| ^ 14 := fun x => by
    rw [show (14 : ℕ) = 2 * 7 by rfl, pow_mul, pow_mul, sq_abs]
  have hmass_le : ∀ s : Fin 4, ∑' i, |lam155 s i| ^ 14 ≤ (caMass caTable155 s : ℝ) := fun s => by
    have h := (abs_le.mp (hmom155 s 14 (by omega) (by omega))).2
    unfold caMass; push_cast
    simpa [hpow14] using (by linarith : ∑' i, lam155 s i ^ 14 ≤ (caMoment caTable155 s 14 : ℝ) + (caSectorEps s : ℝ))
  have hbnd8 : ∀ (s : Fin 4) (c14 : ℚ), (0 : ℚ) < c14 → 0 ≤ caMass caTable155 s →
      (∀ i, |lam155 s i| ^ 14 ≤ (c14 : ℝ)) →
      ∑' i, lam155 s i ^ 112 ≤ (cappedMassQ (caMass caTable155 s) c14 8 : ℝ) := fun s c14 hc hm hcap => by
    have hcm := capped_mass_tsum (fun i => |lam155 s i| ^ 14)
      (by exact_mod_cast hc) (by exact_mod_cast hm)
      (fun i => pow_nonneg (abs_nonneg _) 14) hcap (hsumm155 s 14 (by omega)) (hmass_le s) (r := 8) (by omega)
    have hrew : ∀ i, lam155 s i ^ 112 = (|lam155 s i| ^ 14) ^ 8 := fun i => by
      rw [show (112 : ℕ) = 14 * 8 by rfl, pow_mul, hpow14]
    simp_rw [hrew]; rw [cappedMassQ_cast]; exact hcm.2
  have hO8 : 2 * (∑' i, lam155 1 i ^ 112) + (∑' i, lam155 2 i ^ 112) + 2 * (∑' i, lam155 3 i ^ 112) ≤
      ((2 * cappedMassQ (caMass caTable155 1) caCap155_14_1 8 +
        cappedMassQ (caMass caTable155 2) caCap155_14_2 8 +
        2 * cappedMassQ (caMass caTable155 3) caCap155_14_3 8 : ℚ) : ℝ) := by
    have h1 := hbnd8 1 caCap155_14_1 (by unfold caCap155_14_1; norm_num) hinit.2.2.2.2.2.2.2.2.2.2.1 hcap1
    have h2 := hbnd8 2 caCap155_14_2 (by unfold caCap155_14_2; norm_num) hinit.2.2.2.2.2.2.2.2.2.2.2.1 hcap2
    have h3 := hbnd8 3 caCap155_14_3 (by unfold caCap155_14_3; norm_num) hinit.2.2.2.2.2.2.2.2.2.2.2.2.1 hcap3
    push_cast; linarith
  -- Dominant eigenvalue `i₀` in sector 0 with `caLo155 < |lam155 0 i₀|`
  have hex_dom : ∃ i₀ : ℕ, (caLo155 : ℝ) < |lam155 0 i₀| := by
    by_contra hno; push Not at hno
    have hcap0_lo : ∀ i, |lam155 0 i| ^ 14 ≤ (caLo155_14_hi : ℝ) := fun i =>
      (pow_le_pow_left₀ (abs_nonneg _) (hno i) 14).trans (by exact_mod_cast hpows.2.1)
    have hm0_nn : (0 : ℚ) ≤ caMass caTable155 0 := by
      have hR : (0 : ℝ) ≤ (caMass caTable155 0 : ℝ) :=
        le_trans (tsum_nonneg fun i => pow_nonneg (abs_nonneg _) 14) (hmass_le 0)
      exact_mod_cast hR
    have hS0 := hbnd8 0 caLo155_14_hi (by unfold caLo155_14_hi; norm_num) hm0_nn hcap0_lo
    have hZeq := h155I_eq 112 (by omega)
    have hlt1 : ((cappedMassQ (caMass caTable155 0) caLo155_14_hi 8 +
        (2 * cappedMassQ (caMass caTable155 1) caCap155_14_1 8 +
         cappedMassQ (caMass caTable155 2) caCap155_14_2 8 +
         2 * cappedMassQ (caMass caTable155 3) caCap155_14_3 8) : ℚ) : ℝ) < 1 := by
      exact_mod_cast hinit.1
    push_cast at hlt1 hO8
    linarith
  rcases hex_dom with ⟨i₀, hi₀⟩
  -- Uncapped tail bound on sector 0 minus `i₀`, giving `Z_112(31/2) ≤ caU112_ceil`
  let tRem : ℕ → ℝ := fun i => if i = i₀ then 0 else |lam155 0 i| ^ 14
  have htRem_nn : ∀ i, 0 ≤ tRem i := fun i => by dsimp [tRem]; split_ifs <;> positivity
  have htRem_s : Summable tRem :=
    Summable.of_nonneg_of_le htRem_nn (fun i => by dsimp [tRem]; split_ifs <;> [positivity; exact le_rfl])
      (hsumm155 0 14 (by omega))
  have htRem_sum : ∑' i, tRem i ≤ ((caMass caTable155 0 - caLo155_14_lo : ℚ) : ℝ) := by
    have hadd : (∑' i, tRem i) + |lam155 0 i₀| ^ 14 = ∑' i, |lam155 0 i| ^ 14 := by
      have hpt : ∀ i, tRem i + (if i = i₀ then |lam155 0 i₀| ^ 14 else 0) = |lam155 0 i| ^ 14 := fun i => by
        dsimp [tRem]; by_cases h : i = i₀ <;> simp [h]
      have h1s : Summable (fun i : ℕ => if i = i₀ then |lam155 0 i₀| ^ 14 else 0) :=
        (hasSum_ite_eq i₀ (|lam155 0 i₀| ^ 14)).summable
      have hsum_add := htRem_s.tsum_add h1s
      simp_rw [hpt] at hsum_add; rw [tsum_ite_eq] at hsum_add; exact hsum_add.symm
    have hi₀_14 : (caLo155_14_lo : ℝ) ≤ |lam155 0 i₀| ^ 14 :=
      le_trans (by exact_mod_cast hpows.1)
        (pow_le_pow_left₀ (by unfold caLo155; norm_num) hi₀.le 14)
    have h0 := hmass_le 0
    push_cast; linarith
  have hdiff_nn : 0 ≤ ((caMass caTable155 0 - caLo155_14_lo : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ caMass caTable155 0 - caLo155_14_lo := sub_nonneg.mpr hinit.2.1
    exact_mod_cast this
  have huncap := uncapped_mass_tsum tRem hdiff_nn htRem_nn htRem_s htRem_sum (r := 8) (by omega)
  have hS0_split : (∑' i, lam155 0 i ^ 112) - |lam155 0 i₀| ^ 112 = ∑' i, tRem i ^ 8 := by
    have hpt : ∀ i, tRem i ^ 8 + (if i = i₀ then |lam155 0 i₀| ^ 112 else 0) = lam155 0 i ^ 112 := fun i => by
      dsimp [tRem]
      by_cases h : i = i₀
      · subst h; simp only [↓reduceIte, zero_pow (by omega : 8 ≠ 0), zero_add]
        rw [show (112 : ℕ) = 14 * 8 by rfl, pow_mul, ← hpow14, ← pow_mul]
      · simp only [h, ↓reduceIte, add_zero]
        rw [show (112 : ℕ) = 14 * 8 by rfl, pow_mul, ← hpow14, ← pow_mul]
    have h1s : Summable (fun i : ℕ => if i = i₀ then |lam155 0 i₀| ^ 112 else 0) :=
      (hasSum_ite_eq i₀ (|lam155 0 i₀| ^ 112)).summable
    have hsum_add := huncap.1.tsum_add h1s
    simp_rw [hpt] at hsum_add; rw [tsum_ite_eq] at hsum_add; linarith
  have hZ112_le_U : ∑ k : Fin (Fintype.card (Spin1Cfg n_trial)),
      Real.exp (-(31 / 2 : ℝ) * ascEigs hH0 k) ≤ (caU112_ceil : ℝ) := by
    rw [← matZ_eq_sum_ascEigs hH0 (31 / 2), ← Z_spin1_eq_matZ_shifted,
      Z_spin1_congr_n hn_trial (by omega) (by omega), h155I_eq 112 (by omega)]
    have hc8 : |lam155 0 i₀| ^ 112 ≤ (caCap155_14_0 : ℝ) ^ 8 := by
      rw [show (112 : ℕ) = 14 * 8 by rfl, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) 14) (hcap0 i₀) 8
    have hU_rat : ((caCap155_14_0 ^ 8 + ((caMass caTable155 0 - caLo155_14_lo) ^ 8 +
          (2 * cappedMassQ (caMass caTable155 1) caCap155_14_1 8 +
           cappedMassQ (caMass caTable155 2) caCap155_14_2 8 +
           2 * cappedMassQ (caMass caTable155 3) caCap155_14_3 8)) : ℚ) : ℝ) ≤ (caU112_ceil : ℝ) := by
      exact_mod_cast hinit.2.2.2.2.1
    push_cast at huncap hO8 hU_rat
    linarith [huncap.2]
  -- Apply `rel_tail_of_temp_transfer` (`p = 46, q = 31`, `(31/2) * (46/31) = 23`)
  have htail := rel_tail_of_temp_transfer (ascEigs hH0) k0 (b := 31 / 2) (U := (caU112_ceil : ℝ))
    (R := (caRelTail : ℝ)) (p := 46) (q := 31)
    (by norm_num) (by omega) (by omega) hE0_le
    (by exact_mod_cast hinit.2.2.2.2.2.1) (by unfold caRelTail; norm_num)
    hZ112_le_U (by exact_mod_cast hinit.2.2.2.2.2.2.1)
  have h23_eq : (31 / 2 : ℝ) * (((46 : ℕ) : ℝ) / ((31 : ℕ) : ℝ)) = 23 := by norm_num
  rw [h23_eq] at htail
  exact rel_tail_congr_n hn_trial (by omega) (by omega) (1 / 4) caShift 23 (caRelTail : ℝ) htail

/-! ## Section 3: End-to-End Physical `H_spin1` Sharpened Interval Gap Theorems at `D_* = 1/4` -/

/-- **4-Round Sharpened Continuous-Interval Haldane Gap (`|D - 1/4| ≤ 4 × 10⁻⁶`, `L ≥ 896`, 40× wider!)**:
from ONLY the archived Candidate A center inputs at `D_* = 1/4`, proves unique ground state and
uniform spectral gap `γ_L > Real.log 20 / 368` for EVERY `D ∈ [249996/10^6, 250004/10^6]` and
EVERY even ring `L ≥ 896`! -/
theorem candidate_a_sharp_interval_gap_896
    (h155_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotI (31 / 2) - ((caRawQuad caTable155 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h155_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotZ (31 / 2) - ((caRawQuad caTable155 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h155_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotX (31 / 2) - ((caRawQuad caTable155 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h155_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotF (31 / 2) - ((caRawQuad caTable155 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    (h23_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotI 23 - ((caRawQuad caTable23 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h23_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotZ 23 - ((caRawQuad caTable23 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h23_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotX 23 - ((caRawQuad caTable23 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h23_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotF 23 - ((caRawQuad caTable23 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (1 / 4) rotI).mulVec ψ) +
      (caShift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - 1 / 4| ≤ (4 / 1000000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 896 ≤ L) :
    let hH := H_spin1_isHermitian L (by omega) D rotI
    ∃ k₀ : Spin1Cfg L,
      (∀ k : Spin1Cfg L, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      (∀ k : Spin1Cfg L, k ≠ k₀ → Real.log 20 / 368 < hH.eigenvalues k - hH.eigenvalues k₀) := by
  have hctr := ca_center_seed56_and_tail h155_I h155_Z h155_X h155_F h23_I h23_Z h23_X h23_F
    hn_trial ψ hψ_nz hψ_le
  have hseed := spin1_sharpened_interval_seed (n0 := 56) ⟨28, by omega⟩ (by omega)
    23 caP0 caRelTail caSqrtWitness (4 / 1000000) (1231637 / 10000000) (1214517 / 10000000)
    ca_sharp4_seed_exact (1 / 4) D caShift (by push_cast; exact hD) hctr.1 hctr.2
  have hgap := spin1_bootstrap_chain_gap (n0 := 56) ⟨28, by omega⟩ (by omega) (b0 := 23) (by norm_num)
    caSharp4Chain.tail ca_sharp4_chain_exact D caShift hseed.1 hseed.2 hL_even (by simpa [caSharp4Chain] using hL_ge)
  simpa [caSharp4Chain, show (23 : ℝ) * (2 : ℝ) ^ 4 = 368 by norm_num] using hgap

/-- Characteristic-polynomial (`charpoly.roots`) form of `candidate_a_sharp_interval_gap_896`. -/
theorem candidate_a_sharp_interval_charpoly_gap_896
    (h155_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotI (31 / 2) - ((caRawQuad caTable155 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h155_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotZ (31 / 2) - ((caRawQuad caTable155 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h155_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotX (31 / 2) - ((caRawQuad caTable155 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h155_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotF (31 / 2) - ((caRawQuad caTable155 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    (h23_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotI 23 - ((caRawQuad caTable23 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h23_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotZ 23 - ((caRawQuad caTable23 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h23_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotX 23 - ((caRawQuad caTable23 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h23_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotF 23 - ((caRawQuad caTable23 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (1 / 4) rotI).mulVec ψ) +
      (caShift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - 1 / 4| ≤ (4 / 1000000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 896 ≤ L) :
    ∃ (E₀ : ℝ) (rest : Multiset ℝ),
      (H_spin1 L (by omega) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
      rest.card + 1 = 3 ^ L ∧
      ∀ E ∈ rest, Real.log 20 / 368 < E - E₀ := by
  have hctr := ca_center_seed56_and_tail h155_I h155_Z h155_X h155_F h23_I h23_Z h23_X h23_F
    hn_trial ψ hψ_nz hψ_le
  have hseed := spin1_sharpened_interval_seed (n0 := 56) ⟨28, by omega⟩ (by omega)
    23 caP0 caRelTail caSqrtWitness (4 / 1000000) (1231637 / 10000000) (1214517 / 10000000)
    ca_sharp4_seed_exact (1 / 4) D caShift (by push_cast; exact hD) hctr.1 hctr.2
  have hgap := spin1_bootstrap_chain_charpoly_gap (n0 := 56) ⟨28, by omega⟩ (by omega) (b0 := 23) (by norm_num)
    caSharp4Chain.tail ca_sharp4_chain_exact D caShift hseed.1 hseed.2 hL_even (by simpa [caSharp4Chain] using hL_ge)
  simpa [caSharp4Chain, show (23 : ℝ) * (2 : ℝ) ^ 4 = 368 by norm_num] using hgap

/-- **5-Round Sharpened Continuous-Interval Haldane Gap (`|D - 1/4| ≤ 10⁻⁵`, `L ≥ 1792`, 10× wider!)**:
unique ground state and uniform spectral gap `γ_L > Real.log 20 / 736` for EVERY
`D ∈ [249990/10^6, 250010/10^6]` and EVERY even ring `L ≥ 1792`! -/
theorem candidate_a_sharp_interval_gap_1792
    (h155_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotI (31 / 2) - ((caRawQuad caTable155 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h155_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotZ (31 / 2) - ((caRawQuad caTable155 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h155_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotX (31 / 2) - ((caRawQuad caTable155 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h155_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotF (31 / 2) - ((caRawQuad caTable155 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    (h23_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotI 23 - ((caRawQuad caTable23 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h23_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotZ 23 - ((caRawQuad caTable23 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h23_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotX 23 - ((caRawQuad caTable23 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h23_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotF 23 - ((caRawQuad caTable23 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (1 / 4) rotI).mulVec ψ) +
      (caShift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - 1 / 4| ≤ (10 / 1000000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 1792 ≤ L) :
    let hH := H_spin1_isHermitian L (by omega) D rotI
    ∃ k₀ : Spin1Cfg L,
      (∀ k : Spin1Cfg L, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      (∀ k : Spin1Cfg L, k ≠ k₀ → Real.log 20 / 736 < hH.eigenvalues k - hH.eigenvalues k₀) := by
  have hctr := ca_center_seed56_and_tail h155_I h155_Z h155_X h155_F h23_I h23_Z h23_X h23_F
    hn_trial ψ hψ_nz hψ_le
  have hseed := spin1_sharpened_interval_seed (n0 := 56) ⟨28, by omega⟩ (by omega)
    23 caP0 caRelTail caSqrtWitness (10 / 1000000) (1256300 / 10000000) (1231649 / 10000000)
    ca_sharp5_seed_exact (1 / 4) D caShift (by push_cast; exact hD) hctr.1 hctr.2
  have hgap := spin1_bootstrap_chain_gap (n0 := 56) ⟨28, by omega⟩ (by omega) (b0 := 23) (by norm_num)
    caSharp5Chain.tail ca_sharp5_chain_exact D caShift hseed.1 hseed.2 hL_even (by simpa [caSharp5Chain] using hL_ge)
  simpa [caSharp5Chain, show (23 : ℝ) * (2 : ℝ) ^ 5 = 736 by norm_num] using hgap

/-- Characteristic-polynomial (`charpoly.roots`) form of `candidate_a_sharp_interval_gap_1792`. -/
theorem candidate_a_sharp_interval_charpoly_gap_1792
    (h155_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotI (31 / 2) - ((caRawQuad caTable155 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h155_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotZ (31 / 2) - ((caRawQuad caTable155 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h155_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotX (31 / 2) - ((caRawQuad caTable155 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h155_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotF (31 / 2) - ((caRawQuad caTable155 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    (h23_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotI 23 - ((caRawQuad caTable23 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h23_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotZ 23 - ((caRawQuad caTable23 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h23_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotX 23 - ((caRawQuad caTable23 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h23_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotF 23 - ((caRawQuad caTable23 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (1 / 4) rotI).mulVec ψ) +
      (caShift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - 1 / 4| ≤ (10 / 1000000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 1792 ≤ L) :
    ∃ (E₀ : ℝ) (rest : Multiset ℝ),
      (H_spin1 L (by omega) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
      rest.card + 1 = 3 ^ L ∧
      ∀ E ∈ rest, Real.log 20 / 736 < E - E₀ := by
  have hctr := ca_center_seed56_and_tail h155_I h155_Z h155_X h155_F h23_I h23_Z h23_X h23_F
    hn_trial ψ hψ_nz hψ_le
  have hseed := spin1_sharpened_interval_seed (n0 := 56) ⟨28, by omega⟩ (by omega)
    23 caP0 caRelTail caSqrtWitness (10 / 1000000) (1256300 / 10000000) (1231649 / 10000000)
    ca_sharp5_seed_exact (1 / 4) D caShift (by push_cast; exact hD) hctr.1 hctr.2
  have hgap := spin1_bootstrap_chain_charpoly_gap (n0 := 56) ⟨28, by omega⟩ (by omega) (b0 := 23) (by norm_num)
    caSharp5Chain.tail ca_sharp5_chain_exact D caShift hseed.1 hseed.2 hL_even (by simpa [caSharp5Chain] using hL_ge)
  simpa [caSharp5Chain, show (23 : ℝ) * (2 : ℝ) ^ 5 = 736 by norm_num] using hgap

/-- **6-Round Sharpened Continuous-Interval Haldane Gap (`|D - 1/4| ≤ 1.7 × 10⁻⁵`, `L ≥ 3584`, 17× wider!)**:
unique ground state and uniform spectral gap `γ_L > Real.log 20 / 1472` for EVERY
`D ∈ [249983/10^6, 250017/10^6]` and EVERY even ring `L ≥ 3584`! -/
theorem candidate_a_sharp_interval_gap_3584
    (h155_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotI (31 / 2) - ((caRawQuad caTable155 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h155_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotZ (31 / 2) - ((caRawQuad caTable155 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h155_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotX (31 / 2) - ((caRawQuad caTable155 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h155_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotF (31 / 2) - ((caRawQuad caTable155 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    (h23_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotI 23 - ((caRawQuad caTable23 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h23_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotZ 23 - ((caRawQuad caTable23 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h23_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotX 23 - ((caRawQuad caTable23 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h23_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotF 23 - ((caRawQuad caTable23 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (1 / 4) rotI).mulVec ψ) +
      (caShift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - 1 / 4| ≤ (17 / 1000000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 3584 ≤ L) :
    let hH := H_spin1_isHermitian L (by omega) D rotI
    ∃ k₀ : Spin1Cfg L,
      (∀ k : Spin1Cfg L, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      (∀ k : Spin1Cfg L, k ≠ k₀ → Real.log 20 / 1472 < hH.eigenvalues k - hH.eigenvalues k₀) := by
  have hctr := ca_center_seed56_and_tail h155_I h155_Z h155_X h155_F h23_I h23_Z h23_X h23_F
    hn_trial ψ hψ_nz hψ_le
  have hseed := spin1_sharpened_interval_seed (n0 := 56) ⟨28, by omega⟩ (by omega)
    23 caP0 caRelTail caSqrtWitness (17 / 1000000) (1285314 / 10000000) (1251910 / 10000000)
    ca_sharp6_seed_exact (1 / 4) D caShift (by push_cast; exact hD) hctr.1 hctr.2
  have hgap := spin1_bootstrap_chain_gap (n0 := 56) ⟨28, by omega⟩ (by omega) (b0 := 23) (by norm_num)
    caSharp6Chain.tail ca_sharp6_chain_exact D caShift hseed.1 hseed.2 hL_even (by simpa [caSharp6Chain] using hL_ge)
  simpa [caSharp6Chain, show (23 : ℝ) * (2 : ℝ) ^ 6 = 1472 by norm_num] using hgap

/-- Characteristic-polynomial (`charpoly.roots`) form of `candidate_a_sharp_interval_gap_3584`. -/
theorem candidate_a_sharp_interval_charpoly_gap_3584
    (h155_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotI (31 / 2) - ((caRawQuad caTable155 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h155_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotZ (31 / 2) - ((caRawQuad caTable155 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h155_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotX (31 / 2) - ((caRawQuad caTable155 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h155_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotF (31 / 2) - ((caRawQuad caTable155 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    (h23_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotI 23 - ((caRawQuad caTable23 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h23_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotZ 23 - ((caRawQuad caTable23 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h23_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotX 23 - ((caRawQuad caTable23 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h23_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (1 / 4) caShift rotF 23 - ((caRawQuad caTable23 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (1 / 4) rotI).mulVec ψ) +
      (caShift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - 1 / 4| ≤ (17 / 1000000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 3584 ≤ L) :
    ∃ (E₀ : ℝ) (rest : Multiset ℝ),
      (H_spin1 L (by omega) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
      rest.card + 1 = 3 ^ L ∧
      ∀ E ∈ rest, Real.log 20 / 1472 < E - E₀ := by
  have hctr := ca_center_seed56_and_tail h155_I h155_Z h155_X h155_F h23_I h23_Z h23_X h23_F
    hn_trial ψ hψ_nz hψ_le
  have hseed := spin1_sharpened_interval_seed (n0 := 56) ⟨28, by omega⟩ (by omega)
    23 caP0 caRelTail caSqrtWitness (17 / 1000000) (1285314 / 10000000) (1251910 / 10000000)
    ca_sharp6_seed_exact (1 / 4) D caShift (by push_cast; exact hD) hctr.1 hctr.2
  have hgap := spin1_bootstrap_chain_charpoly_gap (n0 := 56) ⟨28, by omega⟩ (by omega) (b0 := 23) (by norm_num)
    caSharp6Chain.tail ca_sharp6_chain_exact D caShift hseed.1 hseed.2 hL_even (by simpa [caSharp6Chain] using hL_ge)
  simpa [caSharp6Chain, show (23 : ℝ) * (2 : ℝ) ^ 6 = 1472 by norm_num] using hgap

end HaldaneD6Transport.CandidateAIntervals
