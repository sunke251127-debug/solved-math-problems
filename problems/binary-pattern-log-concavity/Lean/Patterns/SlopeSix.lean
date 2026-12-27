import Patterns.SlopeRows

/-!
# Descending affine witnesses for the starting parameter 6

Each list is reduced in the kernel. The denominator of the two rational
endpoints is the same, and their numerators differ by one.
-/

noncomputable section
namespace Patterns.Weighted.Slope
open Axis Set

def word6_4 : Center := ⟨false,false,6,0,11,4,by decide,by decide,by decide⟩

theorem line6_4 :
    Descends 6 4 word6_4 ∧ ∀ z : ℝ, 0 ≤ z →
      word6_4.gap z = 110715/27225 - 550/27225*z := by
  apply from_counts (P:=6) (K:=4) (c:=word6_4) ⟨by decide,by decide⟩ 462 10 165 11 (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [word6_4]
  · norm_num [word6_4]
  norm_num [Ray.rate,firstOddAtLeast]

theorem root6_4 :
    ∃ t ∈ Ioo (434844533678239/1000000000000) (434844533678240/1000000000000),
      Crossing 6 4 word6_4 t := by
  refine bracket (by decide) (by decide) line6_4 (by positivity) (by positivity) ?_ ?_
  · norm_num [Low.oddGap,Switch.loss,Switch.pol,scale,firstOddAtLeast]
  rw [reference,lt_min_iff]
  norm_num [Low.oddGap,Switch.loss,Switch.pol,scale,firstOddAtLeast]

def word6_5 : Center := ⟨false,false,6,0,13,5,by decide,by decide,by decide⟩

theorem line6_5 :
    Descends 6 5 word6_5 ∧ ∀ z : ℝ, 0 ≤ z →
      word6_5.gap z = 390390/81796 - 1638/81796*z := by
  apply from_counts (P:=6) (K:=5) (c:=word6_5) ⟨by decide,by decide⟩ 1287 21 286 13 (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [word6_5]
  · norm_num [word6_5]
  norm_num [Ray.rate,firstOddAtLeast]

theorem root6_5 :
    ∃ t ∈ Ioo (610824596014112/1000000000000) (610824596014113/1000000000000),
      Crossing 6 5 word6_5 t := by
  refine bracket (by decide) (by decide) line6_5 (by positivity) (by positivity) ?_ ?_
  · norm_num [Low.oddGap,Switch.loss,Switch.pol,scale,firstOddAtLeast]
  rw [reference,lt_min_iff]
  norm_num [Low.oddGap,Switch.loss,Switch.pol,scale,firstOddAtLeast]

end Patterns.Weighted.Slope
