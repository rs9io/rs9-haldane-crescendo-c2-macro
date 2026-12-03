import Mathlib.Tactic
import HaldaneMacroBand.D4IntervalFilter
import HaldaneMacroBand.AnchorShiftBridge
import HaldaneMacroBand.AnchorData
import HaldaneMacroBand.MPSCerts.Chord_17

/-!
# Macro-Band Chord `17` (`D ∈ [-0.1400, -0.1350]`, `K = 2` sub-chords, `L ≥ 896`)

Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)
Auto-generated deterministically by `scripts/24_emit_macro_band_lean.py`.
Zero `sorry`, zero `native_decide`, zero external variational oracle!
-/

namespace HaldaneMacroBand.Chords.Chord_17

open Matrix PurityBootstrap.Spin1Hamiltonian
open HaldaneMacroBand.ConvexTLC HaldaneMacroBand.D4IntervalFilter
open HaldaneMacroBand.AnchorShiftBridge HaldaneMacroBand.AnchorData

abbrev tbl0_14 : AnchorTable := tbl14_a_m056
abbrev tbl0_22 : AnchorTable := tbl22_a_m056
abbrev tbl1_14 : AnchorTable := tbl14_a_m054
abbrev tbl1_22 : AnchorTable := tbl22_a_m054

def sub0 : SubChordCert where
  D0 := (-7 / 50)
  D1 := (-27 / 200)
  a0 := (699369 / 500000)
  a1 := (-3529 / 5000)
  tLo := 0
  tHi := (1 / 2)
  sides14 := [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]
  sides22 := [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]
  rays14 := [
    (1, (500811 / 500000), [9, 323, -77, -4431, -967, 10000]),
    (-1, (613263 / 1000000), [262, 2683, -18446, -12066, 100000, -72601]),
    (1, (664537 / 1000000), [124, 892, -7516, -26722, 32324, 100000]),
    (-1, (298409 / 500000), [15, 28, -1163, 1358, 6757, -10000]),
    (1, (674791 / 1000000), [44, -132, -2403, -913, 10000, 9314]),
    (-1, (460107 / 500000), [-5, -427, 543, 5204, -2580, -10000]),
    (1, (94241 / 125000), [33, 263, -1598, -4353, 5234, 10000]),
    (-1, (833631 / 1000000), [16, -364, -627, 5011, 1579, -10000])
  ]
  rays22 := [
    (1, (1002299 / 1000000), [-2, 180, 429, -3642, -2884, 10000]),
    (-1, (689071 / 1000000), [115, 1245, -17597, -2850, 100000, -82242]),
    (1, (354331 / 500000), [18, 872, -2685, -26628, 13696, 100000]),
    (-1, (26477 / 40000), [34, -609, -5983, 22970, 38784, -100000]),
    (1, (363053 / 500000), [123, 131, -17735, -17366, 90078, 100000]),
    (-1, (942097 / 1000000), [-26, -2616, 4856, 45391, -27017, -100000]),
    (1, (405919 / 500000), [8, 192, -1046, -4078, 4263, 10000]),
    (-1, (172591 / 200000), [35, -2182, -4305, 43315, 16161, -100000])
  ]
  lo14 := (9999991 / 10000000)
  lo14_14_lo := (4999937 / 5000000)
  lo14_14_hi := (999987401 / 1000000000)
  cap14_14_0 := (1022948971 / 1000000000)
  cap14_14_1 := (3275431 / 1000000000)
  cap14_14_2 := (312207771 / 1000000000)
  cap14_14_3 := (78276967 / 1000000000)
  u112_ceil := (59956251 / 50000000)
  relTail := (7918199 / 100000000)
  lo22 := (4999943 / 5000000)
  lo22_14_lo := (999840411 / 1000000000)
  lo22_14_hi := (249960103 / 250000000)
  cap22_14_0 := (1032671423 / 1000000000)
  cap22_14_1 := (8056531 / 1000000000)
  cap22_14_2 := (433849091 / 1000000000)
  cap22_14_3 := (63504441 / 500000000)
  p0 := (380723 / 5000000)
  q0 := (141361 / 1000000)
  p1 := (83049 / 1250000)
  q1 := (1025599 / 10000000)
  p2 := (193941 / 5000000)
  q2 := (425517 / 10000000)
  p3 := (8507 / 1000000)
  q3 := (50221 / 10000000)
  p4 := (1251 / 5000000)
  q4 := (539 / 10000000)

private theorem sub0_valid : checkSubChordD4 tbl0_14 tbl1_14 tbl0_22 tbl1_22 sub0 = true := by decide +kernel

def sub1 : SubChordCert where
  D0 := (-7 / 50)
  D1 := (-27 / 200)
  a0 := (699369 / 500000)
  a1 := (-3529 / 5000)
  tLo := (1 / 2)
  tHi := 1
  sides14 := [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
  sides22 := [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]]
  rays14 := [
    (1, (62601 / 62500), [7, 297, 33, -4235, -1411, 10000]),
    (-1, (306617 / 500000), [263, 2668, -18472, -11919, 100000, -72707]),
    (1, (332263 / 500000), [12, 90, -743, -2676, 3190, 10000]),
    (-1, (596753 / 1000000), [15, 27, -1158, 1367, 6732, -10000]),
    (1, (84349 / 125000), [444, -1267, -24122, -9713, 100000, 93737]),
    (-1, (920217 / 1000000), [-5, -429, 546, 5220, -2587, -10000]),
    (1, (376959 / 500000), [33, 262, -1602, -4351, 5248, 10000]),
    (-1, (166727 / 200000), [17, -362, -637, 4997, 1609, -10000])
  ]
  rays22 := [
    (1, (1002297 / 1000000), [-2, 179, 421, -3642, -2848, 10000]),
    (-1, (689029 / 1000000), [115, 1235, -17617, -2718, 100000, -82332]),
    (1, (708591 / 1000000), [18, 874, -2661, -26674, 13520, 100000]),
    (-1, (330913 / 500000), [34, -611, -6009, 23001, 38927, -100000]),
    (1, (181521 / 250000), [123, 161, -17670, -17742, 89527, 100000]),
    (-1, (188417 / 200000), [-26, -2626, 4833, 45528, -26856, -100000]),
    (1, (202957 / 250000), [80, 1920, -10495, -40763, 42809, 100000]),
    (-1, (26967 / 31250), [35, -2176, -4319, 43264, 16226, -100000])
  ]
  lo14 := (9999991 / 10000000)
  lo14_14_lo := (4999937 / 5000000)
  lo14_14_hi := (999987401 / 1000000000)
  cap14_14_0 := (511431593 / 500000000)
  cap14_14_1 := (204667 / 62500000)
  cap14_14_2 := (312222021 / 1000000000)
  cap14_14_3 := (39141113 / 500000000)
  u112_ceil := (119832087 / 100000000)
  relTail := (7868007 / 100000000)
  lo22 := (9999887 / 10000000)
  lo22_14_lo := (999841811 / 1000000000)
  lo22_14_hi := (249960453 / 250000000)
  cap22_14_0 := (41305703 / 40000000)
  cap22_14_1 := (4022619 / 500000000)
  cap22_14_2 := (433771731 / 1000000000)
  cap22_14_3 := (63493109 / 500000000)
  p0 := (9397 / 125000)
  q0 := (702809 / 5000000)
  p1 := (649447 / 10000000)
  q1 := (200599 / 2000000)
  p2 := (73571 / 2000000)
  q2 := (399229 / 10000000)
  p3 := (75227 / 10000000)
  q3 := (10839 / 2500000)
  p4 := (1929 / 10000000)
  q4 := (399 / 10000000)

private theorem sub1_valid : checkSubChordD4 tbl0_14 tbl1_14 tbl0_22 tbl1_22 sub1 = true := by decide +kernel

theorem chord_gap_896 (enc : MacroBandEnclosures) :
    ∀ D : ℝ, ((-7 / 50) : ℝ) ≤ D → D ≤ ((-27 / 200) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : 896 ≤ L,
        ∃ k₀ : Spin1Cfg L,
          (∀ k : Spin1Cfg L,
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
          (∀ k : Spin1Cfg L, k ≠ k₀ →
            Real.log 20 / 352 <
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
                (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀) := by
  have hE0_14 : AnchorEnclosed (-7 / 50) ((699369 / 500000) + (-3529 / 5000) * (-7 / 50)) 14 tbl0_14 := by
    have heq : ((699369 / 500000) + (-3529 / 5000) * (-7 / 50) : ℚ) = aCanon_a_m056 := by norm_num [aCanon_a_m056]
    rw [heq]; exact enc.enc14_a_m056
  have hE0_22 : AnchorEnclosed (-7 / 50) ((699369 / 500000) + (-3529 / 5000) * (-7 / 50)) 22 tbl0_22 := by
    have heq : ((699369 / 500000) + (-3529 / 5000) * (-7 / 50) : ℚ) = aCanon_a_m056 := by norm_num [aCanon_a_m056]
    rw [heq]; exact enc.enc22_a_m056
  have hE1_14 : AnchorEnclosed (-27 / 200) ((699369 / 500000) + (-3529 / 5000) * (-27 / 200)) 14 tbl1_14 := by
    have heq : ((699369 / 500000) + (-3529 / 5000) * (-27 / 200) : ℚ) = aCanon_a_m054 := by norm_num [aCanon_a_m054]
    rw [heq]; exact enc.enc14_a_m054
  have hE1_22 : AnchorEnclosed (-27 / 200) ((699369 / 500000) + (-3529 / 5000) * (-27 / 200)) 22 tbl1_22 := by
    have heq : ((699369 / 500000) + (-3529 / 5000) * (-27 / 200) : ℚ) = aCanon_a_m054 := by norm_num [aCanon_a_m054]
    rw [heq]; exact enc.enc22_a_m054
  have hvar : ∀ (n_t : ℕ) (hnt : n_t = 112) (D' : ℝ), (((-7 / 50) : ℚ) : ℝ) ≤ D' → D' ≤ (((-27 / 200) : ℚ) : ℝ) →
      ∃ ψ : Spin1Cfg n_t → ℝ, 0 < dotProduct ψ ψ ∧
        dotProduct ψ ((H_spin1 n_t (by omega) D' rotI).mulVec ψ) +
          (((((699369 / 500000) : ℚ) : ℝ) + (((-3529 / 5000) : ℚ) : ℝ) * D') * (n_t : ℝ)) * dotProduct ψ ψ ≤ 0 := by
    intro n_t hnt D' h0 h1
    have h0' : ((-7 : ℝ) / 50) ≤ D' := by push_cast at h0; linarith
    have h1' : D' ≤ ((-27 : ℝ) / 200) := by push_cast at h1; linarith
    have hv := HaldaneMacroBand.MPSCerts.Chord_17.variational_bound D' h0' h1' (L := n_t) ⟨56, by omega⟩ (by omega)
    have ha0 : (HaldaneMacroBand.MPSCerts.Chord_17.aIntQ : ℝ) = (((699369 / 500000) : ℚ) : ℝ) := by
      norm_num [HaldaneMacroBand.MPSCerts.Chord_17.aIntQ]
    have ha1 : (HaldaneMacroBand.MPSCerts.Chord_17.aSlQ : ℝ) = (((-3529 / 5000) : ℚ) : ℝ) := by
      norm_num [HaldaneMacroBand.MPSCerts.Chord_17.aSlQ]
    simpa only [ha0, ha1] using hv
  intro D hlo hhi L hLeven hLge
  have hs0 := subchord_gap_896_of_var tbl0_14 tbl1_14 tbl0_22 tbl1_22 sub0 sub0_valid hE0_14 hE1_14 hE0_22 hE1_22 hvar
  have hs1 := subchord_gap_896_of_var tbl0_14 tbl1_14 tbl0_22 tbl1_22 sub1 sub1_valid hE0_14 hE1_14 hE0_22 hE1_22 hvar
  by_cases hm0 : D ≤ ((-11 / 80) : ℝ)
  · exact hs0 D (by dsimp [sub0]; push_cast; linarith) (by dsimp [sub0]; push_cast; linarith) L hLeven hLge
  · exact hs1 D (by dsimp [sub1]; push_cast; linarith) (by dsimp [sub1]; push_cast; linarith) L hLeven hLge

end HaldaneMacroBand.Chords.Chord_17
