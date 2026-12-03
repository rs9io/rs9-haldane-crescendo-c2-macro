import HaldaneD6Transport.SharpenedTransport
import HaldaneD6Transport.CandidateAIntervals
import PurityBootstrap.CandidateA.Certificate
import Mathlib.Tactic

/-!
# Haldane Negative-Anisotropy (`D_* = -3/20`) Sharpened Continuous-Interval Gap Theorems (`RS9-1420`)

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
Date: 1 December 2026

Auto-generated directly from frozen `rs9-haldane-neg015-cuda/data/neg015_final_cert.json`
(zero manual transcription). Instantiates `HaldaneD6Transport.SharpenedTransport` end-to-end on the
concrete `3^L × 3^L` physical spin-1 Hamiltonian `H_spin1` around `D_* = -3/20`, using ONLY the
archived 88 CUDA-certified trace enclosures (`b = 14, 22`, `n = 4..14`, radius `10⁻⁵`) and a single
`L = 112` variational trial vector `ψ`:

1. **Center `D = -3/20` (`neg015_physical_spin1_gap_896` & `charpoly`)**:
   unique ground state and uniform spectral gap `γ_L > Real.log 20 / 352 ≈ 0.00851060` for even `L ≥ 896`.
2. **4-Round Sharpened Interval (`|D + 3/20| ≤ 1.5 × 10⁻⁵`, `L ≥ 896`)**:
   uniform spectral gap `γ_L > Real.log 20 / 352` for EVERY `D ∈ [-150015/10^6, -149985/10^6]`.
3. **5-Round Sharpened Interval (`|D + 3/20| ≤ 2.5 × 10⁻⁵`, `L ≥ 1792`)**:
   uniform spectral gap `γ_L > Real.log 20 / 704` for EVERY `D ∈ [-150025/10^6, -149975/10^6]`.
4. **6-Round Sharpened Interval (`|D + 3/20| ≤ 2.8 × 10⁻⁵`, `L ≥ 3584`)**:
   uniform spectral gap `γ_L > Real.log 20 / 1408` for EVERY `D ∈ [-150028/10^6, -149972/10^6]`.

Zero `sorry`, zero `native_decide`, strictly standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace HaldaneD6Transport.Neg015Intervals

open scoped BigOperators Matrix
open Matrix PurityBootstrap PurityBootstrap.ExactCertificates PurityBootstrap.MomentInit
open PurityBootstrap.CandidateA PurityBootstrap.Spin1Hamiltonian PurityBootstrap.Spin1Transfer
open PurityBootstrap.Spin1PhysicalGap PurityBootstrap.LieTrotter PurityBootstrap.Spin1Interval
open HaldaneD6Transport.MatrixCalculus HaldaneD6Transport.SharpenedTransport
open HaldaneD6Transport.CandidateAIntervals
  (spin1_ascEigs_ground_le_zero_of_rayleigh matZ_ge_one_of_ascEigs_le Z_spin1_congr_n rel_tail_congr_n)

/-! ## Section 1: Frozen 88-Center Tables, Degree-14 Ray Witnesses & Rational Ceilings -/

/-- Exact energy shift `a = 752317/500000` for `D_* = -3/20`. -/
noncomputable def neg015Shift : ℝ := (752317 : ℝ) / 500000

def neg015Table14 : List (ℤ × ℤ × ℤ × ℤ) :=
[
  (241921346741, 136440126, 21225308, 9907938221),
  (1083703, 1319614015, 5124877546, 76883575),
  (18554494935, 603135722, 127197728, 3962212627),
  (30022527, 916747296, 3005633691, 207571011),
  (5965566236, 982770468, 272082154, 2570440962),
  (130208636, 795065431, 2212789337, 347733173),
  (3239748970, 1176693742, 410053224, 1996735498),
  (277934673, 761880098, 1819729813, 473348681),
  (2257364877, 1251160129, 527286699, 1695268491),
  (428169070, 764974264, 1592785071, 578390737),
  (1799376516, 1265377136, 622951607, 1514168905)
]

def neg015Table22 : List (ℤ × ℤ × ℤ × ℤ) :=
[
  (5568903981101, 41984815, 2307038, 36725163985),
  (21906, 1545182545, 13018357201, 17741162),
  (98409659864, 440118941, 38929398, 8674408881),
  (4049342, 870941412, 5602491869, 84456224),
  (16493632749, 947511679, 128885239, 4368565581),
  (40606612, 695825375, 3438250203, 189934654),
  (6278898408, 1253253943, 245729585, 2915040182),
  (133613703, 650402006, 2508623441, 308222932),
  (3528982707, 1374230171, 364793394, 2236041421),
  (263231954, 654117258, 2019183339, 421961453),
  (2449604403, 1392545111, 473680130, 1858381045)
]

def neg015Lo14 : ℚ := ((499999 : ℚ) / 500000)
def neg015Lo22 : ℚ := ((999983 : ℚ) / 1000000)

def neg015Rays14 : List (ℤ × ℚ × List ℤ) :=
[
  (1, ((1001609 : ℚ) / 1000000), [-1529, 23541, 97183, -354644, -456007, 1000000]),
  (-1, ((601487 : ℚ) / 1000000), [3023, 25571, -192886, -104871, 1000000, -732491]),
  (1, ((324791 : ℚ) / 500000), [349, 14328, -18126, -302670, 57019, 1000000]),
  (-1, ((23189 : ℚ) / 40000), [1076, -8336, -79016, 237358, 446162, -1000000]),
  (1, ((332589 : ℚ) / 500000), [4654, -10172, -244713, -110607, 1000000, 942449]),
  (-1, ((923961 : ℚ) / 1000000), [-1271, -41239, 82058, 505148, -333368, -1000000]),
  (1, ((47057 : ℚ) / 62500), [3166, 29130, -152443, -450713, 494465, 1000000]),
  (-1, ((16583 : ℚ) / 20000), [1222, -39208, -45135, 513929, 109134, -1000000])
]

def neg015Rays22 : List (ℤ × ℚ × List ℤ) :=
[
  (1, ((1002217 : ℚ) / 1000000), [-362, 17181, 62218, -350231, -367664, 1000000]),
  (-1, ((68331 : ℚ) / 100000), [1204, 11820, -179656, -20008, 1000000, -827293]),
  (1, ((347593 : ℚ) / 500000), [109, 9670, -15568, -275023, 75511, 1000000]),
  (-1, ((130057 : ℚ) / 200000), [296, -8061, -50975, 252128, 327344, -1000000]),
  (1, ((35929 : ℚ) / 50000), [1256, 995, -179487, -166574, 914623, 1000000]),
  (-1, ((472713 : ℚ) / 500000), [-341, -25764, 58079, 445976, -307527, -1000000]),
  (1, ((405753 : ℚ) / 500000), [777, 19913, -101081, -413701, 408612, 1000000]),
  (-1, ((214771 : ℚ) / 250000), [345, -22037, -42048, 434342, 158889, -1000000])
]

def neg015Lo14_14_lo : ℚ := ((249993 : ℚ) / 250000)
def neg015Lo14_14_hi : ℚ := ((999972001 : ℚ) / 1000000000)
def neg015Cap14_14_0 : ℚ := ((127845389 : ℚ) / 125000000)
def neg015Cap14_14_1 : ℚ := ((1190819 : ℚ) / 500000000)
def neg015Cap14_14_2 : ℚ := ((826211 : ℚ) / 2500000)
def neg015Cap14_14_3 : ℚ := ((72587773 : ℚ) / 1000000000)
def neg015U112_ceil  : ℚ := ((7483971 : ℚ) / 6250000)

def neg015Lo22_14_lo : ℚ := ((499881013 : ℚ) / 500000000)
def neg015Lo22_14_hi : ℚ := ((999762027 : ℚ) / 1000000000)
def neg015Cap22_14_0 : ℚ := ((64468079 : ℚ) / 62500000)
def neg015Cap22_14_1 : ℚ := ((153941 : ℚ) / 25000000)
def neg015Cap22_14_2 : ℚ := ((22790591 : ℚ) / 50000000)
def neg015Cap22_14_3 : ℚ := ((23852221 : ℚ) / 200000000)
def neg015RelTail    : ℚ := ((7812871 : ℚ) / 100000000)

def neg015P0 : ℚ := ((915279 : ℚ) / 10000000)
def neg015Q0 : ℚ := ((55873 : ℚ) / 400000)
def neg015SqrtWitness : ℚ := ((309824307599 : ℚ) / 1000000000000)

def neg015CenterChain : List (ℚ × ℚ) :=
  [
    (((915279 : ℚ) / 10000000), ((55873 : ℚ) / 400000)),
    (((104231 : ℚ) / 1250000), ((1123347 : ℚ) / 10000000)),
    (((580857 : ℚ) / 10000000), ((120673 : ℚ) / 2000000)),
    (((199027 : ℚ) / 10000000), ((120969 : ℚ) / 10000000)),
    (((7229 : ℚ) / 5000000), ((3413 : ℚ) / 10000000))
  ]

def neg015Sharp4Chain : List (ℚ × ℚ) :=
  [
    (((967917 : ℚ) / 10000000), ((1443581 : ℚ) / 10000000)),
    (((935817 : ℚ) / 10000000), ((321197 : ℚ) / 2500000)),
    (((157273 : ℚ) / 2000000), ((183987 : ℚ) / 2000000)),
    (((442013 : ℚ) / 10000000), ((361759 : ℚ) / 10000000)),
    (((92093 : ℚ) / 10000000), ((9349 : ℚ) / 2500000))
  ]

def neg015Sharp5Chain : List (ℚ × ℚ) :=
  [
    (((1003693 : ℚ) / 10000000), ((295101 : ℚ) / 2000000)),
    (((1010021 : ℚ) / 10000000), ((1408473 : ℚ) / 10000000)),
    (((968727 : ℚ) / 10000000), ((125033 : ℚ) / 1000000)),
    (((40247 : ℚ) / 500000), ((884389 : ℚ) / 10000000)),
    (((442511 : ℚ) / 10000000), ((41981 : ℚ) / 1250000)),
    (((22041 : ℚ) / 2500000), ((32189 : ℚ) / 10000000))
  ]

def neg015Sharp6Chain : List (ℚ × ℚ) :=
  [
    (((1014531 : ℚ) / 10000000), ((1485201 : ℚ) / 10000000)),
    (((516657 : ℚ) / 5000000), ((1448419 : ℚ) / 10000000)),
    (((516243 : ℚ) / 5000000), ((275497 : ℚ) / 2000000)),
    (((244413 : ℚ) / 2500000), ((301077 : ℚ) / 2500000)),
    (((393349 : ℚ) / 5000000), ((202969 : ℚ) / 2500000)),
    (((199037 : ℚ) / 5000000), ((54587 : ℚ) / 2000000)),
    (((16551 : ℚ) / 2500000), ((639 : ℚ) / 312500))
  ]

/-! ## Section 2: Pure-Kernel Exact Rational Verification (`decide +kernel`) -/

theorem neg015_rays14_exact :
    checkRay14 neg015Table14 0 (neg015Rays14.getD 0 (1, 1, [])) = true ∧
    checkRay14 neg015Table14 0 (neg015Rays14.getD 1 (-1, 1, [])) = true ∧
    checkRay14 neg015Table14 1 (neg015Rays14.getD 2 (1, 1, [])) = true ∧
    checkRay14 neg015Table14 1 (neg015Rays14.getD 3 (-1, 1, [])) = true ∧
    checkRay14 neg015Table14 2 (neg015Rays14.getD 4 (1, 1, [])) = true ∧
    checkRay14 neg015Table14 2 (neg015Rays14.getD 5 (-1, 1, [])) = true ∧
    checkRay14 neg015Table14 3 (neg015Rays14.getD 6 (1, 1, [])) = true ∧
    checkRay14 neg015Table14 3 (neg015Rays14.getD 7 (-1, 1, [])) = true := by
  decide +kernel

theorem neg015_rays22_exact :
    checkRay14 neg015Table22 0 (neg015Rays22.getD 0 (1, 1, [])) = true ∧
    checkRay14 neg015Table22 0 (neg015Rays22.getD 1 (-1, 1, [])) = true ∧
    checkRay14 neg015Table22 1 (neg015Rays22.getD 2 (1, 1, [])) = true ∧
    checkRay14 neg015Table22 1 (neg015Rays22.getD 3 (-1, 1, [])) = true ∧
    checkRay14 neg015Table22 2 (neg015Rays22.getD 4 (1, 1, [])) = true ∧
    checkRay14 neg015Table22 2 (neg015Rays22.getD 5 (-1, 1, [])) = true ∧
    checkRay14 neg015Table22 3 (neg015Rays22.getD 6 (1, 1, [])) = true ∧
    checkRay14 neg015Table22 3 (neg015Rays22.getD 7 (-1, 1, [])) = true := by
  decide +kernel

theorem neg015_pows14_exact :
    neg015Lo14_14_lo ≤ neg015Lo14 ^ 14 ∧ neg015Lo14 ^ 14 ≤ neg015Lo14_14_hi ∧
    (max (neg015Rays14.getD 0 (1, 1, [])).2.1 (neg015Rays14.getD 1 (-1, 1, [])).2.1) ^ 14 ≤ neg015Cap14_14_0 ∧
    (max (neg015Rays14.getD 2 (1, 1, [])).2.1 (neg015Rays14.getD 3 (-1, 1, [])).2.1) ^ 14 ≤ neg015Cap14_14_1 ∧
    (max (neg015Rays14.getD 4 (1, 1, [])).2.1 (neg015Rays14.getD 5 (-1, 1, [])).2.1) ^ 14 ≤ neg015Cap14_14_2 ∧
    (max (neg015Rays14.getD 6 (1, 1, [])).2.1 (neg015Rays14.getD 7 (-1, 1, [])).2.1) ^ 14 ≤ neg015Cap14_14_3 ∧
    neg015Lo22_14_lo ≤ neg015Lo22 ^ 14 ∧ neg015Lo22 ^ 14 ≤ neg015Lo22_14_hi ∧
    (max (neg015Rays22.getD 0 (1, 1, [])).2.1 (neg015Rays22.getD 1 (-1, 1, [])).2.1) ^ 14 ≤ neg015Cap22_14_0 ∧
    (max (neg015Rays22.getD 2 (1, 1, [])).2.1 (neg015Rays22.getD 3 (-1, 1, [])).2.1) ^ 14 ≤ neg015Cap22_14_1 ∧
    (max (neg015Rays22.getD 4 (1, 1, [])).2.1 (neg015Rays22.getD 5 (-1, 1, [])).2.1) ^ 14 ≤ neg015Cap22_14_2 ∧
    (max (neg015Rays22.getD 6 (1, 1, [])).2.1 (neg015Rays22.getD 7 (-1, 1, [])).2.1) ^ 14 ≤ neg015Cap22_14_3 := by
  decide +kernel

theorem neg015_initial_bounds_exact :
    let m14_0 := caMass neg015Table14 0
    let m14_1 := caMass neg015Table14 1
    let m14_2 := caMass neg015Table14 2
    let m14_3 := caMass neg015Table14 3
    let o14_8 := 2 * cappedMassQ m14_1 neg015Cap14_14_1 8 +
                 cappedMassQ m14_2 neg015Cap14_14_2 8 +
                 2 * cappedMassQ m14_3 neg015Cap14_14_3 8
    let tail14_112 := (m14_0 - neg015Lo14_14_lo) ^ 8 + o14_8
    let m22_0 := caMass neg015Table22 0
    let m22_1 := caMass neg015Table22 1
    let m22_2 := caMass neg015Table22 2
    let m22_3 := caMass neg015Table22 3
    let o22_4 := 2 * cappedMassQ m22_1 neg015Cap22_14_1 4 +
                 cappedMassQ m22_2 neg015Cap22_14_2 4 +
                 2 * cappedMassQ m22_3 neg015Cap22_14_3 4
    let o22_8 := 2 * cappedMassQ m22_1 neg015Cap22_14_1 8 +
                 cappedMassQ m22_2 neg015Cap22_14_2 8 +
                 2 * cappedMassQ m22_3 neg015Cap22_14_3 8
    let tail22_56 := (m22_0 - neg015Lo22_14_lo) ^ 4 + o22_4
    cappedMassQ m14_0 neg015Lo14_14_hi 8 + o14_8 < 1 ∧
    neg015Lo14_14_lo ≤ m14_0 ∧
    cappedMassQ m22_0 neg015Lo22_14_hi 8 + o22_8 < 1 ∧
    neg015Lo22_14_lo ≤ m22_0 ∧
    neg015Cap14_14_0 ^ 8 + tail14_112 ≤ neg015U112_ceil ∧
    (1 : ℚ) < neg015U112_ceil ∧
    (neg015U112_ceil - 1) ^ 11 ≤ neg015RelTail ^ 7 ∧
    1 - (1 + tail22_56 / neg015Lo22_14_lo ^ 4)⁻¹ ^ 2 ≤ neg015P0 ∧
    1 - (1 + neg015RelTail)⁻¹ ^ 2 ≤ neg015Q0 ∧
    0 ≤ tail22_56 ∧
    0 ≤ m14_1 ∧ 0 ≤ m14_2 ∧ 0 ≤ m14_3 ∧
    0 ≤ m22_1 ∧ 0 ≤ m22_2 ∧ 0 ≤ m22_3 := by
  decide +kernel

theorem neg015_center_chain_exact : checkBootstrapChain neg015CenterChain = true := by decide +kernel
theorem neg015_sharp4_chain_exact : checkBootstrapChain neg015Sharp4Chain = true := by decide +kernel
theorem neg015_sharp5_chain_exact : checkBootstrapChain neg015Sharp5Chain = true := by decide +kernel
theorem neg015_sharp6_chain_exact : checkBootstrapChain neg015Sharp6Chain = true := by decide +kernel

theorem neg015_sharp4_seed_exact :
    checkSharpSeed 56 22 neg015P0 neg015RelTail neg015SqrtWitness ((3 : ℚ) / 200000)
      ((967917 : ℚ) / 10000000) ((1443581 : ℚ) / 10000000) = true := by
  decide +kernel

theorem neg015_sharp5_seed_exact :
    checkSharpSeed 56 22 neg015P0 neg015RelTail neg015SqrtWitness ((1 : ℚ) / 40000)
      ((1003693 : ℚ) / 10000000) ((295101 : ℚ) / 2000000) = true := by
  decide +kernel

theorem neg015_sharp6_seed_exact :
    checkSharpSeed 56 22 neg015P0 neg015RelTail neg015SqrtWitness ((7 : ℚ) / 250000)
      ((1014531 : ℚ) / 10000000) ((1485201 : ℚ) / 10000000) = true := by
  decide +kernel

/-! ## Section 3: Exact Center Spatial Seed & Excited-Tail Extraction at `D_* = -3/20` -/

private lemma d4_deg14_extract_dominant_and_tail
    (lam : Fin 4 → ℕ → ℝ) (Z : ℕ → ℝ) (tbl : List (ℤ × ℤ × ℤ × ℤ))
    (lo lo14_lo lo14_hi c14_1 c14_2 c14_3 : ℚ)
    (hsumm : ∀ s : Fin 4, ∀ n : ℕ, 4 ≤ n → Summable (fun i => |lam s i| ^ n))
    (hZ_even : ∀ n : ℕ, Even n → 4 ≤ n →
      Z n = (∑' i, lam 0 i ^ n) + 2 * (∑' i, lam 1 i ^ n) +
            (∑' i, lam 2 i ^ n) + 2 * (∑' i, lam 3 i ^ n))
    (hmom14 : ∀ s : Fin 4, |(∑' i, lam s i ^ 14) - (caMoment tbl s 14 : ℝ)| ≤ (caSectorEps s : ℝ))
    (hcap1 : ∀ i, |lam 1 i| ^ 14 ≤ (c14_1 : ℝ))
    (hcap2 : ∀ i, |lam 2 i| ^ 14 ≤ (c14_2 : ℝ))
    (hcap3 : ∀ i, |lam 3 i| ^ 14 ≤ (c14_3 : ℝ))
    (hc1_pos : (0 : ℚ) < c14_1) (hc2_pos : (0 : ℚ) < c14_2) (hc3_pos : (0 : ℚ) < c14_3)
    (hlo_pos : (0 : ℚ) < lo) (hlo_hi_pos : (0 : ℚ) < lo14_hi)
    (hlo_lo_le : lo14_lo ≤ lo ^ 14) (hlo_le_hi : lo ^ 14 ≤ lo14_hi)
    (hm0_ge : lo14_lo ≤ caMass tbl 0)
    (hm1_nn : 0 ≤ caMass tbl 1) (hm2_nn : 0 ≤ caMass tbl 2) (hm3_nn : 0 ≤ caMass tbl 3)
    (hdom_lt1 : cappedMassQ (caMass tbl 0) lo14_hi 8 +
      (2 * cappedMassQ (caMass tbl 1) c14_1 8 +
       cappedMassQ (caMass tbl 2) c14_2 8 +
       2 * cappedMassQ (caMass tbl 3) c14_3 8) < 1)
    (hZ112_ge1 : 1 ≤ Z 112) :
    ∃ i₀ : ℕ, (lo : ℝ) < |lam 0 i₀| ∧
      (∀ r : ℕ, 1 ≤ r →
        Z (14 * r) - |lam 0 i₀| ^ (14 * r) ≤
          ((caMass tbl 0 - lo14_lo) ^ r +
            (2 * cappedMassQ (caMass tbl 1) c14_1 r +
             cappedMassQ (caMass tbl 2) c14_2 r +
             2 * cappedMassQ (caMass tbl 3) c14_3 r) : ℚ)) := by
  have hpow14 : ∀ x : ℝ, x ^ 14 = |x| ^ 14 := fun x => by
    rw [show (14 : ℕ) = 2 * 7 by rfl, pow_mul, pow_mul, sq_abs]
  have hmass_le : ∀ s : Fin 4, ∑' i, |lam s i| ^ 14 ≤ (caMass tbl s : ℝ) := fun s => by
    have h := (abs_le.mp (hmom14 s)).2
    unfold caMass; push_cast
    simpa [hpow14] using (by linarith : ∑' i, lam s i ^ 14 ≤ (caMoment tbl s 14 : ℝ) + (caSectorEps s : ℝ))
  have hother : ∀ r : ℕ, 1 ≤ r →
      2 * (∑' i, lam 1 i ^ (14 * r)) + (∑' i, lam 2 i ^ (14 * r)) + 2 * (∑' i, lam 3 i ^ (14 * r)) ≤
      ((2 * cappedMassQ (caMass tbl 1) c14_1 r +
        cappedMassQ (caMass tbl 2) c14_2 r +
        2 * cappedMassQ (caMass tbl 3) c14_3 r : ℚ) : ℝ) := fun r hr => by
    have hbnd : ∀ (s : Fin 4) (c14 : ℚ), (0 : ℚ) < c14 → 0 ≤ caMass tbl s →
        (∀ i, |lam s i| ^ 14 ≤ (c14 : ℝ)) →
        ∑' i, lam s i ^ (14 * r) ≤ (cappedMassQ (caMass tbl s) c14 r : ℝ) := fun s c14 hc hm hcap => by
      have hcm := capped_mass_tsum (fun i => |lam s i| ^ 14)
        (by exact_mod_cast hc) (by exact_mod_cast hm)
        (fun i => pow_nonneg (abs_nonneg _) 14) hcap (hsumm s 14 (by omega)) (hmass_le s) hr
      have hrew : ∀ i, lam s i ^ (14 * r) = (|lam s i| ^ 14) ^ r := fun i => by rw [pow_mul, hpow14]
      simp_rw [hrew]; rw [cappedMassQ_cast]; exact hcm.2
    have h1 := hbnd 1 c14_1 hc1_pos hm1_nn hcap1
    have h2 := hbnd 2 c14_2 hc2_pos hm2_nn hcap2
    have h3 := hbnd 3 c14_3 hc3_pos hm3_nn hcap3
    push_cast; linarith
  have hex_dom : ∃ i₀ : ℕ, (lo : ℝ) < |lam 0 i₀| := by
    by_contra hno; push Not at hno
    have hcap0 : ∀ i, |lam 0 i| ^ 14 ≤ (lo14_hi : ℝ) := fun i =>
      (pow_le_pow_left₀ (abs_nonneg _) (hno i) 14).trans (by exact_mod_cast hlo_le_hi)
    have hm0_nn : (0 : ℚ) ≤ caMass tbl 0 := by
      have hR : (0 : ℝ) ≤ (caMass tbl 0 : ℝ) :=
        le_trans (tsum_nonneg fun i => pow_nonneg (abs_nonneg _) 14) (hmass_le 0)
      exact_mod_cast hR
    have hcm0 := capped_mass_tsum (fun i => |lam 0 i| ^ 14)
      (by exact_mod_cast hlo_hi_pos) (by exact_mod_cast hm0_nn)
      (fun i => pow_nonneg (abs_nonneg _) 14) hcap0 (hsumm 0 14 (by omega)) (hmass_le 0) (r := 8) (by omega)
    have hS0 : ∑' i, lam 0 i ^ 112 ≤ (cappedMassQ (caMass tbl 0) lo14_hi 8 : ℝ) := by
      have hrew : ∀ i, lam 0 i ^ 112 = (|lam 0 i| ^ 14) ^ 8 := fun i => by
        rw [show (112 : ℕ) = 14 * 8 by rfl, pow_mul, hpow14]
      simp_rw [hrew]; rw [cappedMassQ_cast]; exact hcm0.2
    have hO8 := hother 8 (by omega)
    have hZ112_eq := hZ_even 112 ⟨56, by omega⟩ (by omega)
    have hlt1 : ((cappedMassQ (caMass tbl 0) lo14_hi 8 +
        (2 * cappedMassQ (caMass tbl 1) c14_1 8 +
         cappedMassQ (caMass tbl 2) c14_2 8 +
         2 * cappedMassQ (caMass tbl 3) c14_3 8) : ℚ) : ℝ) < 1 := by exact_mod_cast hdom_lt1
    push_cast at hlt1 hO8; linarith
  rcases hex_dom with ⟨i₀, hi₀⟩
  refine ⟨i₀, hi₀, fun r hr => ?_⟩
  let tRem : ℕ → ℝ := fun i => if i = i₀ then 0 else |lam 0 i| ^ 14
  have htRem_nn : ∀ i, 0 ≤ tRem i := fun i => by dsimp [tRem]; split_ifs <;> positivity
  have htRem_s : Summable tRem :=
    Summable.of_nonneg_of_le htRem_nn (fun i => by dsimp [tRem]; split_ifs <;> [positivity; exact le_rfl])
      (hsumm 0 14 (by omega))
  have htRem_sum : ∑' i, tRem i ≤ ((caMass tbl 0 - lo14_lo : ℚ) : ℝ) := by
    have hadd : (∑' i, tRem i) + |lam 0 i₀| ^ 14 = ∑' i, |lam 0 i| ^ 14 := by
      have hpt : ∀ i, tRem i + (if i = i₀ then |lam 0 i₀| ^ 14 else 0) = |lam 0 i| ^ 14 := fun i => by
        dsimp [tRem]; by_cases h : i = i₀ <;> simp [h]
      have h1s : Summable (fun i : ℕ => if i = i₀ then |lam 0 i₀| ^ 14 else 0) :=
        (hasSum_ite_eq i₀ (|lam 0 i₀| ^ 14)).summable
      have hsum_add := htRem_s.tsum_add h1s
      simp_rw [hpt] at hsum_add; rw [tsum_ite_eq] at hsum_add; exact hsum_add.symm
    have hi₀_14 : (lo14_lo : ℝ) ≤ |lam 0 i₀| ^ 14 :=
      le_trans (by exact_mod_cast hlo_lo_le) (pow_le_pow_left₀ (by exact_mod_cast hlo_pos.le) hi₀.le 14)
    have h0 := hmass_le 0
    push_cast; linarith
  have hdiff_nn : 0 ≤ ((caMass tbl 0 - lo14_lo : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ caMass tbl 0 - lo14_lo := sub_nonneg.mpr hm0_ge
    exact_mod_cast this
  have huncap := uncapped_mass_tsum tRem hdiff_nn htRem_nn htRem_s htRem_sum hr
  have hJ_split : (∑' i, lam 0 i ^ (14 * r)) - |lam 0 i₀| ^ (14 * r) = ∑' i, tRem i ^ r := by
    have hpt : ∀ i, tRem i ^ r + (if i = i₀ then |lam 0 i₀| ^ (14 * r) else 0) = lam 0 i ^ (14 * r) := fun i => by
      dsimp [tRem]
      by_cases h : i = i₀
      · subst h; simp only [↓reduceIte, zero_pow (by omega : r ≠ 0), zero_add]
        rw [pow_mul, ← hpow14, ← pow_mul]
      · simp only [h, ↓reduceIte, add_zero]
        rw [← hpow14, ← pow_mul]
    have h1s : Summable (fun i : ℕ => if i = i₀ then |lam 0 i₀| ^ (14 * r) else 0) :=
      (hasSum_ite_eq i₀ (|lam 0 i₀| ^ (14 * r))).summable
    have hsum_add := huncap.1.tsum_add h1s
    simp_rw [hpt] at hsum_add; rw [tsum_ite_eq] at hsum_add; linarith
  have hZ_eq := hZ_even (14 * r) ⟨7 * r, by omega⟩ (by omega)
  have hO := hother r hr
  push_cast at huncap hO ⊢
  linarith [huncap.2]

/-- Extracts BOTH the center spatial defect `1 - S(56, 22; -3/20) ≤ neg015P0` AND the exact center
excited-state tail `∑_{k ≠ 0} exp(-22 (ascEigs k - ascEigs 0)) ≤ neg015RelTail` at `L = 112`
directly from the archived 88 trace boxes at `b = 14, 22` and `L = 112` trial vector. -/
theorem neg015_center_seed56_and_tail
    (h14_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 14 - ((caRawQuad neg015Table14 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h14_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 14 - ((caRawQuad neg015Table14 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 14 - ((caRawQuad neg015Table14 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 14 - ((caRawQuad neg015Table14 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    (h22_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 22 - ((caRawQuad neg015Table22 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h22_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 22 - ((caRawQuad neg015Table22 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 22 - ((caRawQuad neg015Table22 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 22 - ((caRawQuad neg015Table22 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (-3 / 20) rotI).mulVec ψ) +
      (neg015Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0) :
    (1 - (spin1SpectralSystem (-3 / 20) neg015Shift).toPuritySystem1D.S 56 (22 : ℝ) ≤ (neg015P0 : ℝ)) ∧
    (1 - (spin1SpectralSystem (-3 / 20) neg015Shift).toPuritySystem1D.T 112 (22 : ℝ) ≤ (neg015Q0 : ℝ)) ∧
    (let hH0 := H_spin1_shifted_isHermitian 112 (by omega) (-3 / 20) neg015Shift rotI
     let k0 : Fin (Fintype.card (Spin1Cfg 112)) := ⟨0, Fintype.card_pos⟩
     ∑ k ∈ Finset.univ.erase k0,
       Real.exp (-(22 : ℝ) * (ascEigs hH0 k - ascEigs hH0 k0)) ≤ (neg015RelTail : ℝ)) := by
  -- Keep `n_trial` abstract throughout all `Fin (Fintype.card (Spin1Cfg n_trial))` steps!
  let sys0 := spin1SpectralSystem (-3 / 20) neg015Shift
  let hH0 := H_spin1_shifted_isHermitian n_trial (by omega) (-3 / 20) neg015Shift rotI
  let k0 : Fin (Fintype.card (Spin1Cfg n_trial)) := ⟨0, Fintype.card_pos⟩
  have hE0_le : ascEigs hH0 k0 ≤ 0 :=
    spin1_ascEigs_ground_le_zero_of_rayleigh (by omega) (-3 / 20) neg015Shift rotI ψ hψ_nz hψ_le
  have hZ112_ge1 : ∀ b : ℝ, 0 < b → (1 : ℝ) ≤ sys0.Z 112 b := fun b hb => by
    rw [spin1SpectralSystem_Z_eq (-3 / 20) neg015Shift ⟨56, by omega⟩ (by omega) hb,
      ← Z_spin1_congr_n hn_trial (by omega) (by omega), Z_spin1_eq_matZ_shifted]
    exact matZ_ge_one_of_ascEigs_le hH0 hb hE0_le
  rcases spin1_D4_sector_moments (-3 / 20) neg015Shift (b := 14) (by norm_num) with
    ⟨lam14, hsumm14, h14I_eq, h14Z_eq, h14X_eq, h14F_eq⟩
  rcases spin1_D4_sector_moments (-3 / 20) neg015Shift (b := 22) (by norm_num) with
    ⟨lam22, hsumm22, h22I_eq, h22Z_eq, h22X_eq, h22F_eq⟩
  have hpows := neg015_pows14_exact
  have hinit := neg015_initial_bounds_exact
  have hr14 := neg015_rays14_exact
  have hr22 := neg015_rays22_exact
  have hmom_of_raw : ∀ (lam : Fin 4 → ℕ → ℝ) (tbl : List (ℤ × ℤ × ℤ × ℤ)) (b : ℝ),
      (∀ n, 4 ≤ n → n ≤ 14 → |((∑' i, lam 0 i ^ n) + 2 * (∑' i, lam 1 i ^ n) + (∑' i, lam 2 i ^ n) + 2 * (∑' i, lam 3 i ^ n)) - ((caRawQuad tbl n).1 : ℝ)| ≤ (caEps : ℝ)) →
      (∀ n, 4 ≤ n → n ≤ 14 → |((∑' i, lam 0 i ^ n) + 2 * (∑' i, lam 1 i ^ n) + (∑' i, lam 2 i ^ n) - 2 * (∑' i, lam 3 i ^ n)) - ((caRawQuad tbl n).2.1 : ℝ)| ≤ (caEps : ℝ)) →
      (∀ n, 4 ≤ n → n ≤ 14 → |((∑' i, lam 0 i ^ n) - (∑' i, lam 2 i ^ n)) - ((caRawQuad tbl n).2.2.1 : ℝ)| ≤ (caEps : ℝ)) →
      (∀ n, 4 ≤ n → n ≤ 14 → |((∑' i, lam 0 i ^ n) - 2 * (∑' i, lam 1 i ^ n) + (∑' i, lam 2 i ^ n)) - ((caRawQuad tbl n).2.2.2 : ℝ)| ≤ (caEps : ℝ)) →
      ∀ s : Fin 4, ∀ n : ℕ, 4 ≤ n → n ≤ 14 → |(∑' i, lam s i ^ n) - (caMoment tbl s n : ℝ)| ≤ (caSectorEps s : ℝ) := by
    intro lam tbl _ hI hZ hX hF s n h4 h14
    have hIb := abs_le.mp (hI n h4 h14)
    have hZb := abs_le.mp (hZ n h4 h14)
    have hXb := abs_le.mp (hX n h4 h14)
    have hFb := abs_le.mp (hF n h4 h14)
    fin_cases s <;> (dsimp [caMoment, caSectorEps]; push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have hmom14 := hmom_of_raw lam14 neg015Table14 14
    (fun n h4 h14 => by rw [← h14I_eq n h4]; exact h14_I n h4 h14)
    (fun n h4 h14 => by rw [← h14Z_eq n h4]; exact h14_Z n h4 h14)
    (fun n h4 h14 => by rw [← h14X_eq n h4]; exact h14_X n h4 h14)
    (fun n h4 h14 => by rw [← h14F_eq n h4]; exact h14_F n h4 h14)
  have hmom22 := hmom_of_raw lam22 neg015Table22 22
    (fun n h4 h14 => by rw [← h22I_eq n h4]; exact h22_I n h4 h14)
    (fun n h4 h14 => by rw [← h22Z_eq n h4]; exact h22_Z n h4 h14)
    (fun n h4 h14 => by rw [← h22X_eq n h4]; exact h22_X n h4 h14)
    (fun n h4 h14 => by rw [← h22F_eq n h4]; exact h22_F n h4 h14)
  have hcap_from_rays : ∀ (lam : Fin 4 → ℕ → ℝ) (tbl : List (ℤ × ℤ × ℤ × ℤ))
      (hsumm : ∀ s n, 4 ≤ n → Summable (fun i => |lam s i| ^ n))
      (hmom : ∀ s n, 4 ≤ n → n ≤ 14 → |(∑' i, lam s i ^ n) - (caMoment tbl s n : ℝ)| ≤ (caSectorEps s : ℝ))
      (s : Fin 4) (rayP rayN : ℤ × ℚ × List ℤ) (c14 : ℚ),
      rayP.1 = 1 → rayN.1 = -1 →
      checkRay14 tbl s rayP = true → checkRay14 tbl s rayN = true →
      (max rayP.2.1 rayN.2.1) ^ 14 ≤ c14 →
      ∀ i, |lam s i| ^ 14 ≤ (c14 : ℝ) := fun lam tbl hs hm s rayP rayN c14 hsp hsn hcp hcn hle i => by
    have hP := polynomial_filter14_ray_tsum (lam s) tbl s rayP hcp (hs s) (hm s) i
    have hN := polynomial_filter14_ray_tsum (lam s) tbl s rayN hcn (hs s) (hm s) i
    rw [hsp] at hP; rw [hsn] at hN; push_cast at hP hN
    have habs : |lam s i| ≤ ((max rayP.2.1 rayN.2.1 : ℚ) : ℝ) := by
      push_cast; rw [abs_le]
      exact ⟨by linarith [le_max_right (rayP.2.1 : ℝ) (rayN.2.1 : ℝ)],
             by linarith [le_max_left (rayP.2.1 : ℝ) (rayN.2.1 : ℝ)]⟩
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 14).trans (by exact_mod_cast hle)
  -- Spatial purity `1 - S(56, 22; -3/20) ≤ neg015P0`
  have hcap22_1 := hcap_from_rays lam22 neg015Table22 hsumm22 hmom22 1 _ _ neg015Cap22_14_1 rfl rfl hr22.2.2.1 hr22.2.2.2.1 hpows.2.2.2.2.2.2.2.2.2.1
  have hcap22_2 := hcap_from_rays lam22 neg015Table22 hsumm22 hmom22 2 _ _ neg015Cap22_14_2 rfl rfl hr22.2.2.2.2.1 hr22.2.2.2.2.2.1 hpows.2.2.2.2.2.2.2.2.2.2.1
  have hcap22_3 := hcap_from_rays lam22 neg015Table22 hsumm22 hmom22 3 _ _ neg015Cap22_14_3 rfl rfl hr22.2.2.2.2.2.2.1 hr22.2.2.2.2.2.2.2 hpows.2.2.2.2.2.2.2.2.2.2.2
  have hdom22 := d4_deg14_extract_dominant_and_tail lam22 (fun n => sys0.Z n 22) neg015Table22
    neg015Lo22 neg015Lo22_14_lo neg015Lo22_14_hi neg015Cap22_14_1 neg015Cap22_14_2 neg015Cap22_14_3
    hsumm22 (fun n hn h4 => by rw [spin1SpectralSystem_Z_eq _ _ hn h4 (by norm_num)]; exact h22I_eq n h4)
    (fun s => hmom22 s 14 (by omega) (by omega)) hcap22_1 hcap22_2 hcap22_3
    (by unfold neg015Cap22_14_1; norm_num) (by unfold neg015Cap22_14_2; norm_num) (by unfold neg015Cap22_14_3; norm_num)
    (by unfold neg015Lo22; norm_num) (by unfold neg015Lo22_14_hi; norm_num)
    hpows.2.2.2.2.2.2.1 hpows.2.2.2.2.2.2.2.1 hinit.2.2.2.1
    hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hinit.2.2.1 (hZ112_ge1 22 (by norm_num))
  have hS56 : 1 - sys0.toPuritySystem1D.S 56 (22 : ℝ) ≤ (neg015P0 : ℝ) := by
    rcases hdom22 with ⟨i₀, hi₀, htail22⟩
    have hpow14 : ∀ x : ℝ, x ^ 14 = |x| ^ 14 := fun x => by
      rw [show (14 : ℕ) = 2 * 7 by rfl, pow_mul, pow_mul, sq_abs]
    set tail56Q : ℚ := (caMass neg015Table22 0 - neg015Lo22_14_lo) ^ 4 +
      (2 * cappedMassQ (caMass neg015Table22 1) neg015Cap22_14_1 4 +
       cappedMassQ (caMass neg015Table22 2) neg015Cap22_14_2 4 +
       2 * cappedMassQ (caMass neg015Table22 3) neg015Cap22_14_3 4)
    have hres56 : sys0.Z 56 22 - |lam22 0 i₀| ^ 56 ≤ (tail56Q : ℝ) := by
      simpa only [show 14 * 4 = 56 from rfl] using htail22 4 (by omega)
    have hZ56_pos : 0 < sys0.Z 56 22 := sys0.Z_pos ⟨28, by omega⟩ (by omega) (by norm_num)
    have hZ112_ge_dom : |lam22 0 i₀| ^ 112 ≤ sys0.Z 112 22 := by
      rw [spin1SpectralSystem_Z_eq _ _ ⟨56, by omega⟩ (by omega) (by norm_num), h22I_eq 112 (by omega)]
      have h0 : |lam22 0 i₀| ^ 112 ≤ ∑' i, lam22 0 i ^ 112 := by
        have hrew : ∀ i, lam22 0 i ^ 112 = |lam22 0 i| ^ 112 := fun i => by
          rw [show (112 : ℕ) = 14 * 8 by rfl, pow_mul, hpow14, ← pow_mul]
        simp_rw [hrew]
        exact (hsumm22 0 112 (by omega)).le_tsum i₀ (fun k _ => pow_nonneg (abs_nonneg _) 112)
      have hnn : ∀ s : Fin 4, 0 ≤ ∑' i, lam22 s i ^ 112 := fun s => by
        have hrew : ∀ i, lam22 s i ^ 112 = |lam22 s i| ^ 112 := fun i => by
          rw [show (112 : ℕ) = 14 * 8 by rfl, pow_mul, hpow14, ← pow_mul]
        simp_rw [hrew]; exact tsum_nonneg fun k => pow_nonneg (abs_nonneg _) 112
      linarith [hnn 1, hnn 2, hnn 3]
    have hlo14_pos : 0 < (neg015Lo22_14_lo : ℝ) := by unfold neg015Lo22_14_lo; norm_num
    have hlo56_pos : 0 < (neg015Lo22_14_lo : ℝ) ^ 4 := pow_pos hlo14_pos 4
    have hdom56_ge : (neg015Lo22_14_lo : ℝ) ^ 4 ≤ |lam22 0 i₀| ^ 56 := by
      rw [show (56 : ℕ) = 14 * 4 by rfl, pow_mul]
      have h14 : (neg015Lo22_14_lo : ℝ) ≤ |lam22 0 i₀| ^ 14 :=
        le_trans (by exact_mod_cast hpows.2.2.2.2.2.2.1)
          (pow_le_pow_left₀ (by unfold neg015Lo22; norm_num) hi₀.le 14)
      exact pow_le_pow_left₀ hlo14_pos.le h14 4
    have hdom56_pos : 0 < |lam22 0 i₀| ^ 56 := lt_of_lt_of_le hlo56_pos hdom56_ge
    have htail_nn : 0 ≤ (tail56Q : ℝ) := by exact_mod_cast hinit.2.2.2.2.2.2.2.2.2.1
    have hrat_le : sys0.Z 56 22 / |lam22 0 i₀| ^ 56 ≤ 1 + (tail56Q : ℝ) / (neg015Lo22_14_lo : ℝ) ^ 4 := by
      have h1 : sys0.Z 56 22 / |lam22 0 i₀| ^ 56 = 1 + (sys0.Z 56 22 - |lam22 0 i₀| ^ 56) / |lam22 0 i₀| ^ 56 := by
        rw [sub_div, div_self hdom56_pos.ne']; ring
      rw [h1]
      linarith [div_le_div_of_nonneg_right hres56 hdom56_pos.le,
        div_le_div_of_nonneg_left htail_nn hlo56_pos hdom56_ge]
    have hinv1 : (1 + (tail56Q : ℝ) / (neg015Lo22_14_lo : ℝ) ^ 4)⁻¹ ≤ |lam22 0 i₀| ^ 56 / sys0.Z 56 22 := by
      have h_inv : ∀ {a b c : ℝ}, 0 < a → 0 < b → a / b ≤ c → c⁻¹ ≤ b / a := fun {a b c} ha hb h => by
        have hc : 0 < c := lt_of_lt_of_le (div_pos ha hb) h
        rw [← one_div, div_le_div_iff₀ hc ha, one_mul, mul_comm]
        exact (div_le_iff₀ hb).mp h
      exact h_inv hZ56_pos hdom56_pos hrat_le
    have hS_ge : (1 + (tail56Q : ℝ) / (neg015Lo22_14_lo : ℝ) ^ 4)⁻¹ ^ 2 ≤ sys0.Z 112 22 / (sys0.Z 56 22) ^ 2 := by
      have hsq : (|lam22 0 i₀| ^ 56 / sys0.Z 56 22) ^ 2 ≤ sys0.Z 112 22 / (sys0.Z 56 22) ^ 2 := by
        rw [div_pow, ← pow_mul]
        exact div_le_div_of_nonneg_right hZ112_ge_dom (pow_nonneg hZ56_pos.le 2)
      exact (pow_le_pow_left₀ (by positivity) hinv1 2).trans hsq
    have hp_rat : (1 : ℝ) - (1 + (tail56Q : ℝ) / (neg015Lo22_14_lo : ℝ) ^ 4)⁻¹ ^ 2 ≤ (neg015P0 : ℝ) := by
      have hp : ((1 - (1 + tail56Q / neg015Lo22_14_lo ^ 4)⁻¹ ^ 2 : ℚ) : ℝ) ≤ (neg015P0 : ℝ) := by
        exact_mod_cast hinit.2.2.2.2.2.2.2.1
      push_cast at hp; exact hp
    unfold PuritySystem1D.S
    change 1 - sys0.Z 112 22 / (sys0.Z 56 22) ^ 2 ≤ (neg015P0 : ℝ)
    linarith
  -- Exact excited-state tail at `b = 22` from `Z_112(14) ≤ neg015U112_ceil` & `11/7` power transfer
  have hcap14_0 := hcap_from_rays lam14 neg015Table14 hsumm14 hmom14 0 _ _ neg015Cap14_14_0 rfl rfl hr14.1 hr14.2.1 hpows.2.2.1
  have hcap14_1 := hcap_from_rays lam14 neg015Table14 hsumm14 hmom14 1 _ _ neg015Cap14_14_1 rfl rfl hr14.2.2.1 hr14.2.2.2.1 hpows.2.2.2.1
  have hcap14_2 := hcap_from_rays lam14 neg015Table14 hsumm14 hmom14 2 _ _ neg015Cap14_14_2 rfl rfl hr14.2.2.2.2.1 hr14.2.2.2.2.2.1 hpows.2.2.2.2.1
  have hcap14_3 := hcap_from_rays lam14 neg015Table14 hsumm14 hmom14 3 _ _ neg015Cap14_14_3 rfl rfl hr14.2.2.2.2.2.2.1 hr14.2.2.2.2.2.2.2 hpows.2.2.2.2.2.1
  have hdom14 := d4_deg14_extract_dominant_and_tail lam14 (fun n => sys0.Z n 14) neg015Table14
    neg015Lo14 neg015Lo14_14_lo neg015Lo14_14_hi neg015Cap14_14_1 neg015Cap14_14_2 neg015Cap14_14_3
    hsumm14 (fun n hn h4 => by rw [spin1SpectralSystem_Z_eq _ _ hn h4 (by norm_num)]; exact h14I_eq n h4)
    (fun s => hmom14 s 14 (by omega) (by omega)) hcap14_1 hcap14_2 hcap14_3
    (by unfold neg015Cap14_14_1; norm_num) (by unfold neg015Cap14_14_2; norm_num) (by unfold neg015Cap14_14_3; norm_num)
    (by unfold neg015Lo14; norm_num) (by unfold neg015Lo14_14_hi; norm_num)
    hpows.1 hpows.2.1 hinit.2.1
    hinit.2.2.2.2.2.2.2.2.2.2.1 hinit.2.2.2.2.2.2.2.2.2.2.2.1 hinit.2.2.2.2.2.2.2.2.2.2.2.2.1
    hinit.1 (hZ112_ge1 14 (by norm_num))
  rcases hdom14 with ⟨i₀_14, _, htail14⟩
  have hZ112_le_U : ∑ k : Fin (Fintype.card (Spin1Cfg n_trial)),
      Real.exp (-(14 : ℝ) * ascEigs hH0 k) ≤ (neg015U112_ceil : ℝ) := by
    rw [← matZ_eq_sum_ascEigs hH0 14, ← Z_spin1_eq_matZ_shifted,
      Z_spin1_congr_n hn_trial (by omega) (by omega),
      ← spin1SpectralSystem_Z_eq (-3 / 20) neg015Shift ⟨56, by omega⟩ (by omega) (by norm_num)]
    change sys0.Z 112 14 ≤ (neg015U112_ceil : ℝ)
    have ht8 : sys0.Z 112 14 - |lam14 0 i₀_14| ^ 112 ≤
        (((caMass neg015Table14 0 - neg015Lo14_14_lo) ^ 8 +
          (2 * cappedMassQ (caMass neg015Table14 1) neg015Cap14_14_1 8 +
           cappedMassQ (caMass neg015Table14 2) neg015Cap14_14_2 8 +
           2 * cappedMassQ (caMass neg015Table14 3) neg015Cap14_14_3 8) : ℚ) : ℝ) := by
      simpa only [show 14 * 8 = 112 from rfl] using htail14 8 (by omega)
    have hc8 : |lam14 0 i₀_14| ^ 112 ≤ (neg015Cap14_14_0 : ℝ) ^ 8 := by
      rw [show (112 : ℕ) = 14 * 8 by rfl, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) 14) (hcap14_0 i₀_14) 8
    have hU_rat : ((neg015Cap14_14_0 ^ 8 + ((caMass neg015Table14 0 - neg015Lo14_14_lo) ^ 8 +
          (2 * cappedMassQ (caMass neg015Table14 1) neg015Cap14_14_1 8 +
           cappedMassQ (caMass neg015Table14 2) neg015Cap14_14_2 8 +
           2 * cappedMassQ (caMass neg015Table14 3) neg015Cap14_14_3 8)) : ℚ) : ℝ) ≤ (neg015U112_ceil : ℝ) := by
      exact_mod_cast hinit.2.2.2.2.1
    push_cast at ht8 hU_rat; linarith
  have htail := rel_tail_of_temp_transfer (ascEigs hH0) k0 (b := 14) (U := (neg015U112_ceil : ℝ))
    (R := (neg015RelTail : ℝ)) (p := 11) (q := 7)
    (by norm_num) (by omega) (by omega) hE0_le
    (by exact_mod_cast hinit.2.2.2.2.2.1) (by unfold neg015RelTail; norm_num)
    hZ112_le_U (by exact_mod_cast hinit.2.2.2.2.2.2.1)
  have h22_eq : (14 : ℝ) * (((11 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) = 22 := by norm_num
  rw [h22_eq] at htail
  have htail112 := rel_tail_congr_n hn_trial (by omega) (by omega) (-3 / 20) neg015Shift 22 (neg015RelTail : ℝ) htail
  have hT112 : 1 - sys0.toPuritySystem1D.T 112 (22 : ℝ) ≤ (neg015Q0 : ℝ) := by
    have hT := spin1_T_transport_sharp (m := 112) ⟨56, by omega⟩ (by omega) (b := 22) (by norm_num)
      (by unfold neg015RelTail; norm_num) (show |(-3 / 20 : ℝ) - (-3 / 20)| ≤ (0 : ℝ) by simp) htail112
    simp only [mul_zero, Real.exp_zero, mul_one] at hT
    have hQ_R : (1 : ℝ) - (1 + (neg015RelTail : ℝ))⁻¹ ^ 2 ≤ (neg015Q0 : ℝ) := by
      have h : ((1 - (1 + neg015RelTail)⁻¹ ^ 2 : ℚ) : ℝ) ≤ (neg015Q0 : ℝ) := by
        exact_mod_cast hinit.2.2.2.2.2.2.2.2.1
      push_cast at h; exact h
    dsimp [sys0]
    linarith
  exact ⟨hS56, hT112, htail112⟩

/-! ## Section 4: End-to-End Physical `H_spin1` Gap Theorems at & around `D_* = -3/20` -/

theorem neg015_physical_spin1_gap_896
    (h14_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 14 - ((caRawQuad neg015Table14 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h14_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 14 - ((caRawQuad neg015Table14 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 14 - ((caRawQuad neg015Table14 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 14 - ((caRawQuad neg015Table14 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    (h22_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 22 - ((caRawQuad neg015Table22 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h22_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 22 - ((caRawQuad neg015Table22 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 22 - ((caRawQuad neg015Table22 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 22 - ((caRawQuad neg015Table22 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (-3 / 20) rotI).mulVec ψ) +
      (neg015Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {L : ℕ} (hL_even : Even L) (hL_ge : 896 ≤ L) :
    let hH := H_spin1_isHermitian L (by omega) (-3 / 20) rotI
    ∃ k₀ : Spin1Cfg L,
      (∀ k : Spin1Cfg L, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      (∀ k : Spin1Cfg L, k ≠ k₀ → Real.log 20 / 352 < hH.eigenvalues k - hH.eigenvalues k₀) := by
  have hctr := neg015_center_seed56_and_tail h14_I h14_Z h14_X h14_F h22_I h22_Z h22_X h22_F
    hn_trial ψ hψ_nz hψ_le
  have hgap := spin1_bootstrap_chain_gap (n0 := 56) ⟨28, by omega⟩ (by omega) (b0 := 22) (by norm_num)
    neg015CenterChain.tail neg015_center_chain_exact (-3 / 20) neg015Shift
    (by simpa [neg015P0] using hctr.1) (by simpa [neg015Q0] using hctr.2.1)
    hL_even (by rw [show 56 * 2 ^ neg015CenterChain.tail.length = 896 by rfl]; exact hL_ge)
  rw [show (22 : ℝ) * (2 : ℝ) ^ neg015CenterChain.tail.length = 352 by
    rw [show neg015CenterChain.tail.length = 4 by rfl]; norm_num] at hgap
  exact hgap

theorem neg015_physical_spin1_charpoly_gap_896
    (h14_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 14 - ((caRawQuad neg015Table14 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h14_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 14 - ((caRawQuad neg015Table14 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 14 - ((caRawQuad neg015Table14 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 14 - ((caRawQuad neg015Table14 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    (h22_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 22 - ((caRawQuad neg015Table22 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h22_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 22 - ((caRawQuad neg015Table22 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 22 - ((caRawQuad neg015Table22 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 22 - ((caRawQuad neg015Table22 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (-3 / 20) rotI).mulVec ψ) +
      (neg015Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {L : ℕ} (hL_even : Even L) (hL_ge : 896 ≤ L) :
    ∃ (E₀ : ℝ) (rest : Multiset ℝ),
      (H_spin1 L (by omega) (-3 / 20) rotI).charpoly.roots = E₀ ::ₘ rest ∧
      rest.card + 1 = 3 ^ L ∧
      ∀ E ∈ rest, Real.log 20 / 352 < E - E₀ := by
  have hctr := neg015_center_seed56_and_tail h14_I h14_Z h14_X h14_F h22_I h22_Z h22_X h22_F
    hn_trial ψ hψ_nz hψ_le
  have hgap := spin1_bootstrap_chain_charpoly_gap (n0 := 56) ⟨28, by omega⟩ (by omega) (b0 := 22) (by norm_num)
    neg015CenterChain.tail neg015_center_chain_exact (-3 / 20) neg015Shift
    (by simpa [neg015P0] using hctr.1) (by simpa [neg015Q0] using hctr.2.1)
    hL_even (by rw [show 56 * 2 ^ neg015CenterChain.tail.length = 896 by rfl]; exact hL_ge)
  rw [show (22 : ℝ) * (2 : ℝ) ^ neg015CenterChain.tail.length = 352 by
    rw [show neg015CenterChain.tail.length = 4 by rfl]; norm_num] at hgap
  exact hgap

theorem neg015_sharp_interval_gap_896
    (h14_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 14 - ((caRawQuad neg015Table14 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h14_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 14 - ((caRawQuad neg015Table14 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 14 - ((caRawQuad neg015Table14 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 14 - ((caRawQuad neg015Table14 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    (h22_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 22 - ((caRawQuad neg015Table22 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h22_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 22 - ((caRawQuad neg015Table22 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 22 - ((caRawQuad neg015Table22 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 22 - ((caRawQuad neg015Table22 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (-3 / 20) rotI).mulVec ψ) +
      (neg015Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - (-3 / 20)| ≤ (3 / 200000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 896 ≤ L) :
    let hH := H_spin1_isHermitian L (by omega) D rotI
    ∃ k₀ : Spin1Cfg L,
      (∀ k : Spin1Cfg L, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      (∀ k : Spin1Cfg L, k ≠ k₀ → Real.log 20 / 352 < hH.eigenvalues k - hH.eigenvalues k₀) := by
  have hctr := neg015_center_seed56_and_tail h14_I h14_Z h14_X h14_F h22_I h22_Z h22_X h22_F
    hn_trial ψ hψ_nz hψ_le
  have hseed := spin1_sharpened_interval_seed (n0 := 56) ⟨28, by omega⟩ (by omega)
    22 neg015P0 neg015RelTail neg015SqrtWitness (((3 : ℚ) / 200000))
    (((967917 : ℚ) / 10000000)) (((1443581 : ℚ) / 10000000))
    neg015_sharp4_seed_exact (-3 / 20) D neg015Shift (by push_cast; exact hD) hctr.1 hctr.2.2
  have hgap := spin1_bootstrap_chain_gap (n0 := 56) ⟨28, by omega⟩ (by omega) (b0 := 22) (by norm_num)
    neg015Sharp4Chain.tail neg015_sharp4_chain_exact D neg015Shift hseed.1 hseed.2 hL_even
    (by rw [show 56 * 2 ^ neg015Sharp4Chain.tail.length = 896 by rfl]; exact hL_ge)
  rw [show (22 : ℝ) * (2 : ℝ) ^ neg015Sharp4Chain.tail.length = 352 by
    rw [show neg015Sharp4Chain.tail.length = 4 by rfl]; norm_num] at hgap
  exact hgap

theorem neg015_sharp_interval_charpoly_gap_896
    (h14_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 14 - ((caRawQuad neg015Table14 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h14_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 14 - ((caRawQuad neg015Table14 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 14 - ((caRawQuad neg015Table14 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 14 - ((caRawQuad neg015Table14 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    (h22_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 22 - ((caRawQuad neg015Table22 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h22_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 22 - ((caRawQuad neg015Table22 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 22 - ((caRawQuad neg015Table22 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 22 - ((caRawQuad neg015Table22 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (-3 / 20) rotI).mulVec ψ) +
      (neg015Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - (-3 / 20)| ≤ (3 / 200000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 896 ≤ L) :
    ∃ (E₀ : ℝ) (rest : Multiset ℝ),
      (H_spin1 L (by omega) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
      rest.card + 1 = 3 ^ L ∧
      ∀ E ∈ rest, Real.log 20 / 352 < E - E₀ := by
  have hctr := neg015_center_seed56_and_tail h14_I h14_Z h14_X h14_F h22_I h22_Z h22_X h22_F
    hn_trial ψ hψ_nz hψ_le
  have hseed := spin1_sharpened_interval_seed (n0 := 56) ⟨28, by omega⟩ (by omega)
    22 neg015P0 neg015RelTail neg015SqrtWitness (((3 : ℚ) / 200000))
    (((967917 : ℚ) / 10000000)) (((1443581 : ℚ) / 10000000))
    neg015_sharp4_seed_exact (-3 / 20) D neg015Shift (by push_cast; exact hD) hctr.1 hctr.2.2
  have hgap := spin1_bootstrap_chain_charpoly_gap (n0 := 56) ⟨28, by omega⟩ (by omega) (b0 := 22) (by norm_num)
    neg015Sharp4Chain.tail neg015_sharp4_chain_exact D neg015Shift hseed.1 hseed.2 hL_even
    (by rw [show 56 * 2 ^ neg015Sharp4Chain.tail.length = 896 by rfl]; exact hL_ge)
  rw [show (22 : ℝ) * (2 : ℝ) ^ neg015Sharp4Chain.tail.length = 352 by
    rw [show neg015Sharp4Chain.tail.length = 4 by rfl]; norm_num] at hgap
  exact hgap

theorem neg015_sharp_interval_gap_1792
    (h14_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 14 - ((caRawQuad neg015Table14 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h14_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 14 - ((caRawQuad neg015Table14 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 14 - ((caRawQuad neg015Table14 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 14 - ((caRawQuad neg015Table14 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    (h22_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 22 - ((caRawQuad neg015Table22 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h22_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 22 - ((caRawQuad neg015Table22 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 22 - ((caRawQuad neg015Table22 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 22 - ((caRawQuad neg015Table22 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (-3 / 20) rotI).mulVec ψ) +
      (neg015Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - (-3 / 20)| ≤ (1 / 40000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 1792 ≤ L) :
    let hH := H_spin1_isHermitian L (by omega) D rotI
    ∃ k₀ : Spin1Cfg L,
      (∀ k : Spin1Cfg L, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      (∀ k : Spin1Cfg L, k ≠ k₀ → Real.log 20 / 704 < hH.eigenvalues k - hH.eigenvalues k₀) := by
  have hctr := neg015_center_seed56_and_tail h14_I h14_Z h14_X h14_F h22_I h22_Z h22_X h22_F
    hn_trial ψ hψ_nz hψ_le
  have hseed := spin1_sharpened_interval_seed (n0 := 56) ⟨28, by omega⟩ (by omega)
    22 neg015P0 neg015RelTail neg015SqrtWitness (((1 : ℚ) / 40000))
    (((1003693 : ℚ) / 10000000)) (((295101 : ℚ) / 2000000))
    neg015_sharp5_seed_exact (-3 / 20) D neg015Shift (by push_cast; exact hD) hctr.1 hctr.2.2
  have hgap := spin1_bootstrap_chain_gap (n0 := 56) ⟨28, by omega⟩ (by omega) (b0 := 22) (by norm_num)
    neg015Sharp5Chain.tail neg015_sharp5_chain_exact D neg015Shift hseed.1 hseed.2 hL_even
    (by rw [show 56 * 2 ^ neg015Sharp5Chain.tail.length = 1792 by rfl]; exact hL_ge)
  rw [show (22 : ℝ) * (2 : ℝ) ^ neg015Sharp5Chain.tail.length = 704 by
    rw [show neg015Sharp5Chain.tail.length = 5 by rfl]; norm_num] at hgap
  exact hgap

theorem neg015_sharp_interval_charpoly_gap_1792
    (h14_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 14 - ((caRawQuad neg015Table14 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h14_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 14 - ((caRawQuad neg015Table14 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 14 - ((caRawQuad neg015Table14 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 14 - ((caRawQuad neg015Table14 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    (h22_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 22 - ((caRawQuad neg015Table22 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h22_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 22 - ((caRawQuad neg015Table22 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 22 - ((caRawQuad neg015Table22 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 22 - ((caRawQuad neg015Table22 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (-3 / 20) rotI).mulVec ψ) +
      (neg015Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - (-3 / 20)| ≤ (1 / 40000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 1792 ≤ L) :
    ∃ (E₀ : ℝ) (rest : Multiset ℝ),
      (H_spin1 L (by omega) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
      rest.card + 1 = 3 ^ L ∧
      ∀ E ∈ rest, Real.log 20 / 704 < E - E₀ := by
  have hctr := neg015_center_seed56_and_tail h14_I h14_Z h14_X h14_F h22_I h22_Z h22_X h22_F
    hn_trial ψ hψ_nz hψ_le
  have hseed := spin1_sharpened_interval_seed (n0 := 56) ⟨28, by omega⟩ (by omega)
    22 neg015P0 neg015RelTail neg015SqrtWitness (((1 : ℚ) / 40000))
    (((1003693 : ℚ) / 10000000)) (((295101 : ℚ) / 2000000))
    neg015_sharp5_seed_exact (-3 / 20) D neg015Shift (by push_cast; exact hD) hctr.1 hctr.2.2
  have hgap := spin1_bootstrap_chain_charpoly_gap (n0 := 56) ⟨28, by omega⟩ (by omega) (b0 := 22) (by norm_num)
    neg015Sharp5Chain.tail neg015_sharp5_chain_exact D neg015Shift hseed.1 hseed.2 hL_even
    (by rw [show 56 * 2 ^ neg015Sharp5Chain.tail.length = 1792 by rfl]; exact hL_ge)
  rw [show (22 : ℝ) * (2 : ℝ) ^ neg015Sharp5Chain.tail.length = 704 by
    rw [show neg015Sharp5Chain.tail.length = 5 by rfl]; norm_num] at hgap
  exact hgap

theorem neg015_sharp_interval_gap_3584
    (h14_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 14 - ((caRawQuad neg015Table14 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h14_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 14 - ((caRawQuad neg015Table14 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 14 - ((caRawQuad neg015Table14 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 14 - ((caRawQuad neg015Table14 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    (h22_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 22 - ((caRawQuad neg015Table22 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h22_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 22 - ((caRawQuad neg015Table22 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 22 - ((caRawQuad neg015Table22 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 22 - ((caRawQuad neg015Table22 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (-3 / 20) rotI).mulVec ψ) +
      (neg015Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - (-3 / 20)| ≤ (7 / 250000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 3584 ≤ L) :
    let hH := H_spin1_isHermitian L (by omega) D rotI
    ∃ k₀ : Spin1Cfg L,
      (∀ k : Spin1Cfg L, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      (∀ k : Spin1Cfg L, k ≠ k₀ → Real.log 20 / 1408 < hH.eigenvalues k - hH.eigenvalues k₀) := by
  have hctr := neg015_center_seed56_and_tail h14_I h14_Z h14_X h14_F h22_I h22_Z h22_X h22_F
    hn_trial ψ hψ_nz hψ_le
  have hseed := spin1_sharpened_interval_seed (n0 := 56) ⟨28, by omega⟩ (by omega)
    22 neg015P0 neg015RelTail neg015SqrtWitness (((7 : ℚ) / 250000))
    (((1014531 : ℚ) / 10000000)) (((1485201 : ℚ) / 10000000))
    neg015_sharp6_seed_exact (-3 / 20) D neg015Shift (by push_cast; exact hD) hctr.1 hctr.2.2
  have hgap := spin1_bootstrap_chain_gap (n0 := 56) ⟨28, by omega⟩ (by omega) (b0 := 22) (by norm_num)
    neg015Sharp6Chain.tail neg015_sharp6_chain_exact D neg015Shift hseed.1 hseed.2 hL_even
    (by rw [show 56 * 2 ^ neg015Sharp6Chain.tail.length = 3584 by rfl]; exact hL_ge)
  rw [show (22 : ℝ) * (2 : ℝ) ^ neg015Sharp6Chain.tail.length = 1408 by
    rw [show neg015Sharp6Chain.tail.length = 6 by rfl]; norm_num] at hgap
  exact hgap

theorem neg015_sharp_interval_charpoly_gap_3584
    (h14_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 14 - ((caRawQuad neg015Table14 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h14_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 14 - ((caRawQuad neg015Table14 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 14 - ((caRawQuad neg015Table14 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h14_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 14 - ((caRawQuad neg015Table14 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    (h22_I : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotI 22 - ((caRawQuad neg015Table22 n).1 : ℝ)| ≤ (caEps : ℝ))
    (h22_Z : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotZ 22 - ((caRawQuad neg015Table22 n).2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_X : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotX 22 - ((caRawQuad neg015Table22 n).2.2.1 : ℝ)| ≤ (caEps : ℝ))
    (h22_F : ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ 14 →
      |Z_spin1 n (by omega) (-3 / 20) neg015Shift rotF 22 - ((caRawQuad neg015Table22 n).2.2.2 : ℝ)| ≤ (caEps : ℝ))
    {n_trial : ℕ} (hn_trial : n_trial = 112)
    (ψ : Spin1Cfg n_trial → ℝ) (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_spin1 n_trial (by omega) (-3 / 20) rotI).mulVec ψ) +
      (neg015Shift * (n_trial : ℝ)) * dotProduct ψ ψ ≤ 0)
    {D : ℝ} (hD : |D - (-3 / 20)| ≤ (7 / 250000 : ℝ))
    {L : ℕ} (hL_even : Even L) (hL_ge : 3584 ≤ L) :
    ∃ (E₀ : ℝ) (rest : Multiset ℝ),
      (H_spin1 L (by omega) D rotI).charpoly.roots = E₀ ::ₘ rest ∧
      rest.card + 1 = 3 ^ L ∧
      ∀ E ∈ rest, Real.log 20 / 1408 < E - E₀ := by
  have hctr := neg015_center_seed56_and_tail h14_I h14_Z h14_X h14_F h22_I h22_Z h22_X h22_F
    hn_trial ψ hψ_nz hψ_le
  have hseed := spin1_sharpened_interval_seed (n0 := 56) ⟨28, by omega⟩ (by omega)
    22 neg015P0 neg015RelTail neg015SqrtWitness (((7 : ℚ) / 250000))
    (((1014531 : ℚ) / 10000000)) (((1485201 : ℚ) / 10000000))
    neg015_sharp6_seed_exact (-3 / 20) D neg015Shift (by push_cast; exact hD) hctr.1 hctr.2.2
  have hgap := spin1_bootstrap_chain_charpoly_gap (n0 := 56) ⟨28, by omega⟩ (by omega) (b0 := 22) (by norm_num)
    neg015Sharp6Chain.tail neg015_sharp6_chain_exact D neg015Shift hseed.1 hseed.2 hL_even
    (by rw [show 56 * 2 ^ neg015Sharp6Chain.tail.length = 3584 by rfl]; exact hL_ge)
  rw [show (22 : ℝ) * (2 : ℝ) ^ neg015Sharp6Chain.tail.length = 1408 by
    rw [show neg015Sharp6Chain.tail.length = 6 by rfl]; norm_num] at hgap
  exact hgap

end HaldaneD6Transport.Neg015Intervals
