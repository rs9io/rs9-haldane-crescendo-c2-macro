import Mathlib.Tactic
import HaldaneMacroBand.D4IntervalFilter
import HaldaneMacroBand.AnchorShiftBridge
import HaldaneMacroBand.AnchorData
import HaldaneMacroBand.MPSCerts.Chord_15

/-!
# Macro-Band Chord `15` (`D ∈ [-0.1475, -0.1450]`, `K = 1` sub-chords, `L ≥ 896`)

Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)
Auto-generated deterministically by `scripts/24_emit_macro_band_lean.py`.
Zero `sorry`, zero `native_decide`, zero external variational oracle!
-/

namespace HaldaneMacroBand.Chords.Chord_15

open Matrix PurityBootstrap.Spin1Hamiltonian
open HaldaneMacroBand.ConvexTLC HaldaneMacroBand.D4IntervalFilter
open HaldaneMacroBand.AnchorShiftBridge HaldaneMacroBand.AnchorData

abbrev tbl0_14 : AnchorTable := tbl14_a_m059
abbrev tbl0_22 : AnchorTable := tbl22_a_m059
abbrev tbl1_14 : AnchorTable := tbl14_a_m058
abbrev tbl1_22 : AnchorTable := tbl22_a_m058

def sub0 : SubChordCert where
  D0 := (-59 / 400)
  D1 := (-29 / 200)
  a0 := (139837 / 100000)
  a1 := (-1771 / 2500)
  tLo := 0
  tHi := 1
  sides14 := [[0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 0], [1, 1, 0, 1], [0, 0, 1, 0], [1, 1, 0, 1], [0, 0, 1, 0], [1, 1, 0, 1], [0, 0, 1, 0], [1, 1, 0, 1]]
  sides22 := [[0, 1, 0, 1], [0, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 0], [1, 1, 0, 1], [0, 0, 1, 0], [1, 1, 0, 1], [0, 0, 1, 0], [1, 1, 0, 1], [0, 0, 1, 0], [1, 1, 0, 1]]
  rays14 := [
    (1, (200337 / 200000), [-12, 250, 849, -3678, -4123, 10000]),
    (-1, (303093 / 500000), [26, 272, -1828, -1269, 10000, -7218]),
    (1, (657117 / 1000000), [87, 1050, -5191, -27611, 21824, 100000]),
    (-1, (117449 / 200000), [12, -16, -978, 1756, 5730, -10000]),
    (1, (133661 / 200000), [42, -151, -2350, -676, 10000, 9095]),
    (-1, (230887 / 250000), [-6, -426, 584, 5179, -2714, -10000]),
    (1, (376739 / 500000), [32, 287, -1540, -4486, 5000, 10000]),
    (-1, (415229 / 500000), [127, -3884, -4712, 51247, 11405, -100000])
  ]
  rays22 := [
    (1, (1002353 / 1000000), [-3, 174, 574, -3536, -3482, 10000]),
    (-1, (685647 / 1000000), [119, 1198, -17898, -2181, 100000, -82602]),
    (1, (350549 / 500000), [16, 879, -2373, -26593, 12246, 100000]),
    (-1, (327919 / 500000), [32, -681, -5664, 23743, 36608, -100000]),
    (1, (45059 / 62500), [124, 29, -17892, -16000, 91940, 100000]),
    (-1, (945107 / 1000000), [-29, -2599, 5205, 45029, -28582, -100000]),
    (1, (811861 / 1000000), [8, 194, -1034, -4095, 4194, 10000]),
    (-1, (860291 / 1000000), [34, -2212, -4130, 43523, 15553, -100000])
  ]
  lo14 := (9999987 / 10000000)
  lo14_14_lo := (4999909 / 5000000)
  lo14_14_hi := (999981801 / 1000000000)
  cap14_14_0 := (1023850119 / 1000000000)
  cap14_14_1 := (349871 / 125000000)
  cap14_14_2 := (328422279 / 1000000000)
  cap14_14_3 := (18551859 / 250000000)
  u112_ceil := (24152927 / 20000000)
  relTail := (8457149 / 100000000)
  lo22 := (4999919 / 5000000)
  lo22_14_lo := (999773223 / 1000000000)
  lo22_14_hi := (124971653 / 125000000)
  cap22_14_0 := (206690121 / 200000000)
  cap22_14_1 := (6932697 / 1000000000)
  cap22_14_2 := (453663373 / 1000000000)
  cap22_14_3 := (12162849 / 100000000)
  p0 := (893203 / 10000000)
  q0 := (749367 / 5000000)
  p1 := (875107 / 10000000)
  q1 := (1333187 / 10000000)
  p2 := (744017 / 10000000)
  q2 := (960667 / 10000000)
  p3 := (106051 / 2500000)
  q3 := (96649 / 2500000)
  p4 := (90341 / 10000000)
  q4 := (21119 / 5000000)

private theorem sub0_valid : checkSubChordD4 tbl0_14 tbl1_14 tbl0_22 tbl1_22 sub0 = true := by decide +kernel

theorem chord_gap_896 (enc : MacroBandEnclosures) :
    ∀ D : ℝ, ((-59 / 400) : ℝ) ≤ D → D ≤ ((-29 / 200) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : 896 ≤ L,
        ∃ k₀ : Spin1Cfg L,
          (∀ k : Spin1Cfg L,
            (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀ ≤
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k) ∧
          (∀ k : Spin1Cfg L, k ≠ k₀ →
            Real.log 20 / 352 <
              (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k -
                (H_spin1_isHermitian L (by omega) D rotI).eigenvalues k₀) := by
  have hE0_14 : AnchorEnclosed (-59 / 400) ((139837 / 100000) + (-1771 / 2500) * (-59 / 400)) 14 tbl0_14 := by
    have heq : ((139837 / 100000) + (-1771 / 2500) * (-59 / 400) : ℚ) = aCanon_a_m059 := by norm_num [aCanon_a_m059]
    rw [heq]; exact enc.enc14_a_m059
  have hE0_22 : AnchorEnclosed (-59 / 400) ((139837 / 100000) + (-1771 / 2500) * (-59 / 400)) 22 tbl0_22 := by
    have heq : ((139837 / 100000) + (-1771 / 2500) * (-59 / 400) : ℚ) = aCanon_a_m059 := by norm_num [aCanon_a_m059]
    rw [heq]; exact enc.enc22_a_m059
  have hE1_14 : AnchorEnclosed (-29 / 200) ((139837 / 100000) + (-1771 / 2500) * (-29 / 200)) 14 tbl1_14 := by
    have heq : ((139837 / 100000) + (-1771 / 2500) * (-29 / 200) : ℚ) = aCanon_a_m058 := by norm_num [aCanon_a_m058]
    rw [heq]; exact enc.enc14_a_m058
  have hE1_22 : AnchorEnclosed (-29 / 200) ((139837 / 100000) + (-1771 / 2500) * (-29 / 200)) 22 tbl1_22 := by
    have heq : ((139837 / 100000) + (-1771 / 2500) * (-29 / 200) : ℚ) = aCanon_a_m058 := by norm_num [aCanon_a_m058]
    rw [heq]; exact enc.enc22_a_m058
  have hvar : ∀ (n_t : ℕ) (hnt : n_t = 112) (D' : ℝ), (((-59 / 400) : ℚ) : ℝ) ≤ D' → D' ≤ (((-29 / 200) : ℚ) : ℝ) →
      ∃ ψ : Spin1Cfg n_t → ℝ, 0 < dotProduct ψ ψ ∧
        dotProduct ψ ((H_spin1 n_t (by omega) D' rotI).mulVec ψ) +
          (((((139837 / 100000) : ℚ) : ℝ) + (((-1771 / 2500) : ℚ) : ℝ) * D') * (n_t : ℝ)) * dotProduct ψ ψ ≤ 0 := by
    intro n_t hnt D' h0 h1
    have h0' : ((-59 : ℝ) / 400) ≤ D' := by push_cast at h0; linarith
    have h1' : D' ≤ ((-29 : ℝ) / 200) := by push_cast at h1; linarith
    have hv := HaldaneMacroBand.MPSCerts.Chord_15.variational_bound D' h0' h1' (L := n_t) ⟨56, by omega⟩ (by omega)
    have ha0 : (HaldaneMacroBand.MPSCerts.Chord_15.aIntQ : ℝ) = (((139837 / 100000) : ℚ) : ℝ) := by
      norm_num [HaldaneMacroBand.MPSCerts.Chord_15.aIntQ]
    have ha1 : (HaldaneMacroBand.MPSCerts.Chord_15.aSlQ : ℝ) = (((-1771 / 2500) : ℚ) : ℝ) := by
      norm_num [HaldaneMacroBand.MPSCerts.Chord_15.aSlQ]
    simpa only [ha0, ha1] using hv
  intro D hlo hhi L hLeven hLge
  have hs0 := subchord_gap_896_of_var tbl0_14 tbl1_14 tbl0_22 tbl1_22 sub0 sub0_valid hE0_14 hE1_14 hE0_22 hE1_22 hvar
  exact hs0 D (by dsimp [sub0]; push_cast; linarith) (by dsimp [sub0]; push_cast; linarith) L hLeven hLge

end HaldaneMacroBand.Chords.Chord_15
