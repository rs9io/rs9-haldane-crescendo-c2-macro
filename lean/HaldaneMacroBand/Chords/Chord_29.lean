import Mathlib.Tactic
import HaldaneMacroBand.D4IntervalFilter
import HaldaneMacroBand.AnchorShiftBridge
import HaldaneMacroBand.AnchorData
import HaldaneMacroBand.MPSCerts.Chord_29

/-!
# Macro-Band Chord `29` (`D ∈ [+0.2350, +0.2400]`, `K = 1` sub-chords, `L ≥ 896`)

Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)
Auto-generated deterministically by `scripts/24_emit_macro_band_lean.py`.
Zero `sorry`, zero `native_decide`, zero external variational oracle!
-/

namespace HaldaneMacroBand.Chords.Chord_29

open Matrix PurityBootstrap.Spin1Hamiltonian
open HaldaneMacroBand.ConvexTLC HaldaneMacroBand.D4IntervalFilter
open HaldaneMacroBand.AnchorShiftBridge HaldaneMacroBand.AnchorData

abbrev tbl0_14 : AnchorTable := tbl14_a_p094
abbrev tbl0_22 : AnchorTable := tbl22_a_p094
abbrev tbl1_14 : AnchorTable := tbl14_a_p096
abbrev tbl1_22 : AnchorTable := tbl22_a_p096

def sub0 : SubChordCert where
  D0 := (47 / 200)
  D1 := (6 / 25)
  a0 := (1394509 / 1000000)
  a1 := (-1517 / 2500)
  tLo := 0
  tHi := 1
  sides14 := [[1, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1]]
  sides22 := [[1, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1]]
  rays14 := [
    (1, (250393 / 250000), [8, 279, -45, -4134, -1043, 10000]),
    (-1, (151203 / 250000), [253, 2493, -17998, -11141, 100000, -73713]),
    (1, (155477 / 200000), [11, 188, -363, -3636, 335, 10000]),
    (-1, (294927 / 500000), [201, 729, -15372, 7708, 88614, -100000]),
    (1, (780307 / 1000000), [25, 318, -1086, -4793, 3193, 10000]),
    (-1, (764623 / 1000000), [300, -2775, -13641, 45034, 41237, -100000]),
    (1, (347719 / 500000), [44, 15, -2344, -2211, 9148, 10000]),
    (-1, (113673 / 125000), [-5, -393, 480, 5005, -2222, -10000])
  ]
  rays22 := [
    (1, (1001639 / 1000000), [-16, 1684, 3536, -35201, -25391, 100000]),
    (-1, (170063 / 250000), [11, 115, -1683, -237, 10000, -8312]),
    (1, (41141 / 50000), [0, 147, 132, -3385, -1512, 10000]),
    (-1, (330977 / 500000), [69, -178, -11364, 16139, 71630, -100000]),
    (1, (834151 / 1000000), [47, 2364, -5299, -45514, 19385, 100000]),
    (-1, (158859 / 200000), [78, -1803, -10057, 38981, 41084, -100000]),
    (1, (75369 / 100000), [117, 519, -16330, -22108, 81119, 100000]),
    (-1, (934989 / 1000000), [-16, -2329, 3206, 43054, -18639, -100000])
  ]
  lo14 := (1999999 / 2000000)
  lo14_14_lo := (999993 / 1000000)
  lo14_14_hi := (999993001 / 1000000000)
  cap14_14_0 := (511117149 / 500000000)
  cap14_14_1 := (29437857 / 1000000000)
  cap14_14_2 := (969543 / 31250000)
  cap14_14_3 := (264522321 / 1000000000)
  u112_ceil := (476959 / 400000)
  relTail := (7501889 / 100000000)
  lo22 := (9999903 / 10000000)
  lo22_14_lo := (62491513 / 62500000)
  lo22_14_hi := (999864209 / 1000000000)
  cap22_14_0 := (511596033 / 500000000)
  cap22_14_1 := (65203027 / 1000000000)
  cap22_14_2 := (78963329 / 1000000000)
  cap22_14_3 := (3121627 / 8000000)
  p0 := (472807 / 5000000)
  q0 := (673489 / 5000000)
  p1 := (13111 / 156250)
  q1 := (524171 / 5000000)
  p2 := (548237 / 10000000)
  q2 := (102607 / 2000000)
  p3 := (16183 / 1000000)
  q3 := (41833 / 5000000)
  p4 := (8773 / 10000000)
  q4 := (199 / 1250000)

private theorem sub0_valid : checkSubChordD4 tbl0_14 tbl1_14 tbl0_22 tbl1_22 sub0 = true := by decide +kernel

theorem chord_gap_896 (enc : MacroBandEnclosures) :
    ∀ D : ℝ, ((47 / 200) : ℝ) ≤ D → D ≤ ((6 / 25) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : 896 ≤ L,
        ∃ k₀ : Spin1Cfg L,
          (∀ k : Spin1Cfg L,
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
          (∀ k : Spin1Cfg L, k ≠ k₀ →
            Real.log 20 / 352 <
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
                (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀) := by
  have hE0_14 : AnchorEnclosed (47 / 200) ((1394509 / 1000000) + (-1517 / 2500) * (47 / 200)) 14 tbl0_14 := by
    have heq : ((1394509 / 1000000) + (-1517 / 2500) * (47 / 200) : ℚ) = aCanon_a_p094 := by norm_num [aCanon_a_p094]
    rw [heq]; exact enc.enc14_a_p094
  have hE0_22 : AnchorEnclosed (47 / 200) ((1394509 / 1000000) + (-1517 / 2500) * (47 / 200)) 22 tbl0_22 := by
    have heq : ((1394509 / 1000000) + (-1517 / 2500) * (47 / 200) : ℚ) = aCanon_a_p094 := by norm_num [aCanon_a_p094]
    rw [heq]; exact enc.enc22_a_p094
  have hE1_14 : AnchorEnclosed (6 / 25) ((1394509 / 1000000) + (-1517 / 2500) * (6 / 25)) 14 tbl1_14 := by
    have heq : ((1394509 / 1000000) + (-1517 / 2500) * (6 / 25) : ℚ) = aCanon_a_p096 := by norm_num [aCanon_a_p096]
    rw [heq]; exact enc.enc14_a_p096
  have hE1_22 : AnchorEnclosed (6 / 25) ((1394509 / 1000000) + (-1517 / 2500) * (6 / 25)) 22 tbl1_22 := by
    have heq : ((1394509 / 1000000) + (-1517 / 2500) * (6 / 25) : ℚ) = aCanon_a_p096 := by norm_num [aCanon_a_p096]
    rw [heq]; exact enc.enc22_a_p096
  have hvar : ∀ (n_t : ℕ) (hnt : n_t = 112) (D' : ℝ), (((47 / 200) : ℚ) : ℝ) ≤ D' → D' ≤ (((6 / 25) : ℚ) : ℝ) →
      ∃ ψ : Spin1Cfg n_t → ℝ, 0 < dotProduct ψ ψ ∧
        dotProduct ψ ((H_spin1 n_t (by omega) D' rotI).mulVec ψ) +
          (((((1394509 / 1000000) : ℚ) : ℝ) + (((-1517 / 2500) : ℚ) : ℝ) * D') * (n_t : ℝ)) * dotProduct ψ ψ ≤ 0 := by
    intro n_t hnt D' h0 h1
    have h0' : ((47 : ℝ) / 200) ≤ D' := by push_cast at h0; linarith
    have h1' : D' ≤ ((6 : ℝ) / 25) := by push_cast at h1; linarith
    have hv := HaldaneMacroBand.MPSCerts.Chord_29.variational_bound D' h0' h1' (L := n_t) ⟨56, by omega⟩ (by omega)
    have ha0 : (HaldaneMacroBand.MPSCerts.Chord_29.aIntQ : ℝ) = (((1394509 / 1000000) : ℚ) : ℝ) := by
      norm_num [HaldaneMacroBand.MPSCerts.Chord_29.aIntQ]
    have ha1 : (HaldaneMacroBand.MPSCerts.Chord_29.aSlQ : ℝ) = (((-1517 / 2500) : ℚ) : ℝ) := by
      norm_num [HaldaneMacroBand.MPSCerts.Chord_29.aSlQ]
    simpa only [ha0, ha1] using hv
  intro D hlo hhi L hLeven hLge
  have hs0 := subchord_gap_896_of_var tbl0_14 tbl1_14 tbl0_22 tbl1_22 sub0 sub0_valid hE0_14 hE1_14 hE0_22 hE1_22 hvar
  exact hs0 D (by dsimp [sub0]; push_cast; linarith) (by dsimp [sub0]; push_cast; linarith) L hLeven hLge

end HaldaneMacroBand.Chords.Chord_29
