import Mathlib.Tactic
import HaldaneMacroBand.D4IntervalFilter
import HaldaneMacroBand.AnchorShiftBridge
import HaldaneMacroBand.AnchorData
import HaldaneMacroBand.MPSCerts.Chord_14

/-!
# Macro-Band Chord `14` (`D ∈ [-0.1500, -0.1475]`, `K = 2` sub-chords, `L ≥ 896`)

Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)
Auto-generated deterministically by `scripts/24_emit_macro_band_lean.py`.
Zero `sorry`, zero `native_decide`, zero external variational oracle!
-/

namespace HaldaneMacroBand.Chords.Chord_14

open Matrix PurityBootstrap.Spin1Hamiltonian
open HaldaneMacroBand.ConvexTLC HaldaneMacroBand.D4IntervalFilter
open HaldaneMacroBand.AnchorShiftBridge HaldaneMacroBand.AnchorData

abbrev tbl0_14 : AnchorTable := tbl14_a_m060
abbrev tbl0_22 : AnchorTable := tbl22_a_m060
abbrev tbl1_14 : AnchorTable := tbl14_a_m059
abbrev tbl1_22 : AnchorTable := tbl22_a_m059

def sub0 : SubChordCert where
  D0 := (-3 / 20)
  D1 := (-59 / 400)
  a0 := (1398193 / 1000000)
  a1 := (-887 / 1250)
  tLo := 0
  tHi := (1 / 2)
  sides14 := [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]
  sides22 := [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]
  rays14 := [
    (1, (15651 / 15625), [-12, 250, 852, -3677, -4139, 10000]),
    (-1, (120873 / 200000), [30, 259, -1921, -1073, 10000, -7311]),
    (1, (654327 / 1000000), [64, 1243, -3676, -28968, 14494, 100000]),
    (-1, (585129 / 1000000), [116, -525, -8802, 20944, 50457, -100000]),
    (1, (133391 / 200000), [45, -127, -2400, -883, 10000, 9247]),
    (-1, (7391 / 8000), [-14, -411, 850, 5042, -3408, -10000]),
    (1, (753287 / 1000000), [32, 290, -1528, -4501, 4957, 10000]),
    (-1, (829811 / 1000000), [13, -388, -478, 5119, 1165, -10000])
  ]
  rays22 := [
    (1, (1002309 / 1000000), [-35, 1728, 6066, -35164, -36138, 100000]),
    (-1, (342317 / 500000), [12, 119, -1793, -213, 10000, -8264]),
    (1, (69841 / 100000), [13, 921, -1981, -27020, 10003, 100000]),
    (-1, (653563 / 1000000), [31, -745, -5359, 24498, 34522, -100000]),
    (1, (719881 / 1000000), [125, 83, -17925, -16508, 91556, 100000]),
    (-1, (945407 / 1000000), [-34, -2578, 5837, 44620, -30825, -100000]),
    (1, (811727 / 1000000), [78, 1968, -10205, -41170, 41307, 100000]),
    (-1, (429817 / 500000), [35, -2196, -4250, 43383, 16047, -100000])
  ]
  lo14 := (9999987 / 10000000)
  lo14_14_lo := (4999909 / 5000000)
  lo14_14_hi := (999981801 / 1000000000)
  cap14_14_0 := (204709931 / 200000000)
  cap14_14_1 := (659277 / 250000000)
  cap14_14_2 := (330054011 / 1000000000)
  cap14_14_3 := (18350531 / 250000000)
  u112_ceil := (24096397 / 20000000)
  relTail := (1034619 / 12500000)
  lo22 := (1249979 / 1250000)
  lo22_14_lo := (39990593 / 40000000)
  lo22_14_hi := (499882413 / 500000000)
  cap22_14_0 := (41312627 / 40000000)
  cap22_14_1 := (410607 / 62500000)
  cap22_14_2 := (56960449 / 125000000)
  cap22_14_3 := (120334507 / 1000000000)
  p0 := (915459 / 10000000)
  q0 := (735207 / 5000000)
  p1 := (884443 / 10000000)
  q1 := (1289607 / 10000000)
  p2 := (728257 / 10000000)
  q2 := (111067 / 1250000)
  p3 := (382817 / 10000000)
  q3 := (19923 / 625000)
  p4 := (34103 / 5000000)
  q4 := (3447 / 1250000)

private theorem sub0_valid : checkSubChordD4 tbl0_14 tbl1_14 tbl0_22 tbl1_22 sub0 = true := by decide +kernel

def sub1 : SubChordCert where
  D0 := (-3 / 20)
  D1 := (-59 / 400)
  a0 := (1398193 / 1000000)
  a1 := (-887 / 1250)
  tLo := (1 / 2)
  tHi := 1
  sides14 := [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
  sides22 := [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
  rays14 := [
    (1, (15651 / 15625), [-12, 250, 850, -3678, -4127, 10000]),
    (-1, (120871 / 200000), [259, 2731, -18232, -12859, 100000, -72067]),
    (1, (65431 / 100000), [64, 1243, -3669, -28976, 14453, 100000]),
    (-1, (73139 / 125000), [116, -524, -8812, 20947, 50509, -100000]),
    (1, (666947 / 1000000), [447, -1246, -24029, -9075, 100000, 92724]),
    (-1, (230957 / 250000), [-10, -419, 713, 5114, -3052, -10000]),
    (1, (150657 / 200000), [32, 290, -1530, -4500, 4965, 10000]),
    (-1, (82981 / 100000), [13, -388, -476, 5118, 1161, -10000])
  ]
  rays22 := [
    (1, (250577 / 250000), [-35, 1727, 6028, -35175, -35954, 100000]),
    (-1, (684629 / 1000000), [12, 119, -1795, -204, 10000, -8270]),
    (1, (87299 / 125000), [135, 9218, -19837, -270357, 100028, 1000000]),
    (-1, (653543 / 1000000), [31, -744, -5379, 24496, 34641, -100000]),
    (1, (179969 / 250000), [125, 68, -17921, -16372, 91658, 100000]),
    (-1, (37813 / 40000), [-3, -259, 551, 4482, -2968, -10000]),
    (1, (811727 / 1000000), [78, 1986, -10150, -41329, 41064, 100000]),
    (-1, (859689 / 1000000), [34, -2208, -4164, 43484, 15708, -100000])
  ]
  lo14 := (9999987 / 10000000)
  lo14_14_lo := (4999909 / 5000000)
  lo14_14_hi := (999981801 / 1000000000)
  cap14_14_0 := (204709931 / 200000000)
  cap14_14_1 := (2636149 / 1000000000)
  cap14_14_2 := (164909509 / 500000000)
  cap14_14_3 := (36700443 / 500000000)
  u112_ceil := (7530119 / 6250000)
  relTail := (82769 / 1000000)
  lo22 := (4999917 / 5000000)
  lo22_14_lo := (7998141 / 8000000)
  lo22_14_hi := (499883813 / 500000000)
  cap22_14_0 := (1032801249 / 1000000000)
  cap22_14_1 := (3283671 / 500000000)
  cap22_14_2 := (455130571 / 1000000000)
  cap22_14_3 := (120442339 / 1000000000)
  p0 := (906491 / 10000000)
  q0 := (735203 / 5000000)
  p1 := (436349 / 5000000)
  q1 := (1279757 / 10000000)
  p2 := (141777 / 2000000)
  q2 := (862729 / 10000000)
  p3 := (179281 / 5000000)
  q3 := (146769 / 5000000)
  p4 := (733 / 125000)
  q4 := (22889 / 10000000)

private theorem sub1_valid : checkSubChordD4 tbl0_14 tbl1_14 tbl0_22 tbl1_22 sub1 = true := by decide +kernel

theorem chord_gap_896 (enc : MacroBandEnclosures) :
    ∀ D : ℝ, ((-3 / 20) : ℝ) ≤ D → D ≤ ((-59 / 400) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : 896 ≤ L,
        ∃ k₀ : Spin1Cfg L,
          (∀ k : Spin1Cfg L,
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
          (∀ k : Spin1Cfg L, k ≠ k₀ →
            Real.log 20 / 352 <
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
                (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀) := by
  have hE0_14 : AnchorEnclosed (-3 / 20) ((1398193 / 1000000) + (-887 / 1250) * (-3 / 20)) 14 tbl0_14 := by
    have heq : ((1398193 / 1000000) + (-887 / 1250) * (-3 / 20) : ℚ) = aCanon_a_m060 := by norm_num [aCanon_a_m060]
    rw [heq]; exact enc.enc14_a_m060
  have hE0_22 : AnchorEnclosed (-3 / 20) ((1398193 / 1000000) + (-887 / 1250) * (-3 / 20)) 22 tbl0_22 := by
    have heq : ((1398193 / 1000000) + (-887 / 1250) * (-3 / 20) : ℚ) = aCanon_a_m060 := by norm_num [aCanon_a_m060]
    rw [heq]; exact enc.enc22_a_m060
  have hE1_14 : AnchorEnclosed (-59 / 400) ((1398193 / 1000000) + (-887 / 1250) * (-59 / 400)) 14 tbl1_14 := by
    have heq : ((1398193 / 1000000) + (-887 / 1250) * (-59 / 400) : ℚ) = aCanon_a_m059 := by norm_num [aCanon_a_m059]
    rw [heq]; exact enc.enc14_a_m059
  have hE1_22 : AnchorEnclosed (-59 / 400) ((1398193 / 1000000) + (-887 / 1250) * (-59 / 400)) 22 tbl1_22 := by
    have heq : ((1398193 / 1000000) + (-887 / 1250) * (-59 / 400) : ℚ) = aCanon_a_m059 := by norm_num [aCanon_a_m059]
    rw [heq]; exact enc.enc22_a_m059
  have hvar : ∀ (n_t : ℕ) (hnt : n_t = 112) (D' : ℝ), (((-3 / 20) : ℚ) : ℝ) ≤ D' → D' ≤ (((-59 / 400) : ℚ) : ℝ) →
      ∃ ψ : Spin1Cfg n_t → ℝ, 0 < dotProduct ψ ψ ∧
        dotProduct ψ ((H_spin1 n_t (by omega) D' rotI).mulVec ψ) +
          (((((1398193 / 1000000) : ℚ) : ℝ) + (((-887 / 1250) : ℚ) : ℝ) * D') * (n_t : ℝ)) * dotProduct ψ ψ ≤ 0 := by
    intro n_t hnt D' h0 h1
    have h0' : ((-3 : ℝ) / 20) ≤ D' := by push_cast at h0; linarith
    have h1' : D' ≤ ((-59 : ℝ) / 400) := by push_cast at h1; linarith
    have hv := HaldaneMacroBand.MPSCerts.Chord_14.variational_bound D' h0' h1' (L := n_t) ⟨56, by omega⟩ (by omega)
    have ha0 : (HaldaneMacroBand.MPSCerts.Chord_14.aIntQ : ℝ) = (((1398193 / 1000000) : ℚ) : ℝ) := by
      norm_num [HaldaneMacroBand.MPSCerts.Chord_14.aIntQ]
    have ha1 : (HaldaneMacroBand.MPSCerts.Chord_14.aSlQ : ℝ) = (((-887 / 1250) : ℚ) : ℝ) := by
      norm_num [HaldaneMacroBand.MPSCerts.Chord_14.aSlQ]
    simpa only [ha0, ha1] using hv
  intro D hlo hhi L hLeven hLge
  have hs0 := subchord_gap_896_of_var tbl0_14 tbl1_14 tbl0_22 tbl1_22 sub0 sub0_valid hE0_14 hE1_14 hE0_22 hE1_22 hvar
  have hs1 := subchord_gap_896_of_var tbl0_14 tbl1_14 tbl0_22 tbl1_22 sub1 sub1_valid hE0_14 hE1_14 hE0_22 hE1_22 hvar
  by_cases hm0 : D ≤ ((-119 / 800) : ℝ)
  · exact hs0 D (by dsimp [sub0]; push_cast; linarith) (by dsimp [sub0]; push_cast; linarith) L hLeven hLge
  · exact hs1 D (by dsimp [sub1]; push_cast; linarith) (by dsimp [sub1]; push_cast; linarith) L hLeven hLge

end HaldaneMacroBand.Chords.Chord_14
