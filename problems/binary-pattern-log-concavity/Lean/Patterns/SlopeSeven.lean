import Patterns.SlopeRows

/-!
# Descending affine witnesses for the starting parameter 7

Each list is reduced in the kernel. The denominator of the two rational
endpoints is the same, and their numerators differ by one.
-/

noncomputable section
namespace Patterns.Weighted.Slope
open Axis Set

def word7_4 : Center := ⟨false,false,7,0,12,4,by decide,by decide,by decide⟩

theorem line7_4 :
    Descends 7 4 word7_4 ∧ ∀ z : ℝ, 0 ≤ z →
      word7_4.gap z = 920205/245025 - 3300/245025*z := by
  apply from_counts (P:=7) (K:=4) (c:=word7_4) ⟨by decide,by decide⟩ 924 10 495 66 (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [word7_4]
  · norm_num [word7_4]
  norm_num [Ray.rate,firstOddAtLeast]

theorem root7_4 :
    ∃ t ∈ Ioo (840330481009685/1000000000000) (840330481009686/1000000000000),
      Crossing 7 4 word7_4 t := by
  refine bracket (by decide) (by decide) line7_4 (by positivity) (by positivity) ?_ ?_
  · norm_num [Low.oddGap,Switch.loss,Switch.pol,scale,firstOddAtLeast]
  rw [reference,lt_min_iff]
  norm_num [Low.oddGap,Switch.loss,Switch.pol,scale,firstOddAtLeast]

def word7_6 : Center := ⟨false,false,7,0,16,6,by decide,by decide,by decide⟩

theorem line7_6 :
    Descends 7 6 word7_6 ∧ ∀ z : ℝ, 0 ≤ z →
      word7_6.gap z = 16460080/3312400 - 30240/3312400*z := by
  apply from_counts (P:=7) (K:=6) (c:=word7_6) ⟨by decide,by decide⟩ 8008 36 1820 120 (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [word7_6]
  · norm_num [word7_6]
  norm_num [Ray.rate,firstOddAtLeast]

theorem root7_6 :
    ∃ t ∈ Ioo (31656392277482638/1000000000000) (31656392277482639/1000000000000),
      Crossing 7 6 word7_6 t := by
  refine bracket (by decide) (by decide) line7_6 (by positivity) (by positivity) ?_ ?_
  · norm_num [Low.oddGap,Switch.loss,Switch.pol,scale,firstOddAtLeast]
  rw [reference,lt_min_iff]
  norm_num [Low.oddGap,Switch.loss,Switch.pol,scale,firstOddAtLeast]

end Patterns.Weighted.Slope
