import Patterns.ManyRootsCount
import Patterns.DimerSignGap

/-!
# The score cutoff cannot be lowered to ten

One split already obstructs a uniform two-root conclusion.
Completing the square gives strict positivity at every weight.
-/

noncomputable section
namespace Patterns.Weighted.ManyRoots
open Axis Joint Space DimerSign

variable {z : ℝ}

def ten : Center := ⟨false,false,3,3,24,10,by decide,by decide,by decide⟩

theorem ten_entry {k i y : ℕ} (hk : 9 ≤ k) (he : entry 6 0 k 24 k i = (y:ℤ)) :
    coeff ten k i = (y:ℝ) := by
  have h : ten.n < k+degreeShift ten+(k+rowShift ten)+2*ten.p := by
    change 24 < k+0+(k+0)+2*6
    omega
  rw [compute (c:=ten) (k:=k) (by decide) (by omega) h i]
  change (entry 6 0 k 24 k i : ℝ) = _
  rw [he,Int.cast_natCast]

theorem ten_left (hz : 0 ≤ z) : ten.row z 9 = 134587+1224*z := by
  have ha : atMost ten 9 1 := top_bound (by decide) (by decide)
  rw [affine hz ha,
    ten_entry (k:=9) (i:=0) (y:=134587) (by decide) (by decide),
    ten_entry (k:=9) (i:=1) (y:=1224) (by decide) (by decide)] <;> norm_num

theorem ten_middle (hz : 0 ≤ z) : ten.row z 10 = 10626+9*z := by
  have ha : atMost ten 10 1 := top_bound (by decide) (by decide)
  rw [affine hz ha,
    ten_entry (k:=10) (i:=0) (y:=10626) (by decide) (by decide),
    ten_entry (k:=10) (i:=1) (y:=9) (by decide) (by decide)] <;> norm_num

theorem ten_right (hz : 0 ≤ z) : ten.row z 11 = 276 := by
  have ha : atMost ten 11 0 := top_bound (by decide) (by decide)
  rw [constant hz ha,
    ten_entry (k:=11) (i:=0) (y:=276) (by decide) (by decide)] <;> norm_num

theorem ten_identity (hz : 0 ≤ z) :
    324*wordDet ten z = (162*z-146556)^2+3069478800 := by
  change 324*((ten.row z 10)^2-ten.row z 9*ten.row z 11) = _
  rw [ten_left hz,ten_middle hz,ten_right hz]
  ring

theorem ten_strict (hz : 0 ≤ z) : 0 < wordDet ten z := by
  have h : 0 < 324*wordDet ten z := by
    rw [ten_identity hz]
    positivity
  exact pos_of_mul_pos_right h (by norm_num)

end Patterns.Weighted.ManyRoots
