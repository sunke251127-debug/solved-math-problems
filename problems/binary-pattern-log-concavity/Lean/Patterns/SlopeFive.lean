import Patterns.SlopeRows

/-!
# Descending affine witnesses for the starting parameter 5

Each list is reduced in the kernel. The denominator of the two rational
endpoints is the same, and their numerators differ by one.
-/

noncomputable section
namespace Patterns.Weighted.Slope
open Axis Set

def word5_5 : Center := ⟨false,false,5,0,12,5,by decide,by decide,by decide⟩

theorem line5_4 :
    Descends 5 4 word5_5 ∧ ∀ z : ℝ, 0 ≤ z →
      word5_5.gap z = 23166/4356 - 126/4356*z := by
  apply from_counts (P:=5) (K:=4) (c:=word5_5) ⟨by decide,by decide⟩ 495 21 66 1 (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [word5_5]
  · norm_num [word5_5]
  norm_num [Ray.rate,firstOddAtLeast]

theorem root5_4 :
    ∃ t ∈ Ioo (504318170538311/1000000000000) (504318170538312/1000000000000),
      Crossing 5 4 word5_5 t := by
  refine bracket (by decide) (by decide) line5_4 (by positivity) (by positivity) ?_ ?_
  · norm_num [Low.oddGap,Switch.loss,Switch.pol,scale,firstOddAtLeast]
  rw [reference,lt_min_iff]
  norm_num [Low.oddGap,Switch.loss,Switch.pol,scale,firstOddAtLeast]

theorem line5_5 :
    Descends 5 5 word5_5 ∧ ∀ z : ℝ, 0 ≤ z →
      word5_5.gap z = 23166/4356 - 126/4356*z := by
  apply from_counts (P:=5) (K:=5) (c:=word5_5) ⟨by decide,by decide⟩ 495 21 66 1 (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [word5_5]
  · norm_num [word5_5]
  norm_num [Ray.rate,firstOddAtLeast]

theorem root5_5 :
    ∃ t ∈ Ioo (504318170538311/1000000000000) (504318170538312/1000000000000),
      Crossing 5 5 word5_5 t := by
  refine bracket (by decide) (by decide) line5_5 (by positivity) (by positivity) ?_ ?_
  · norm_num [Low.oddGap,Switch.loss,Switch.pol,scale,firstOddAtLeast]
  rw [reference,lt_min_iff]
  norm_num [Low.oddGap,Switch.loss,Switch.pol,scale,firstOddAtLeast]

end Patterns.Weighted.Slope
