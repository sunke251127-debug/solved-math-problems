import Patterns.BoxOrient

/-!
# Direction II at score three, the first two length bands

For band i write n = i p + a with 1 ≤ a ≤ p after removing
the offset. A numeric suffix fixes a. Otherwise x measures the
excess above its lower bound and y the distance to the next band.
On the tail x is the excess length and y the excess parameter.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open CoefficientBox.B

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {x y z : ℝ}

theorem II_band1_1 (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirII (6+y) (7+y) 1 0 0 0 z := by
  have h := check_II (6+Y) (7+Y) 1 0 0 0
    (by decide +kernel) (le_refl 0) hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem II_band1_2 (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirII (5+y) (7+y) 2 0 0 0 z := by
  have h := check_II (5+Y) (7+Y) 2 0 0 0
    (by decide +kernel) (le_refl 0) hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem II_band1 (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirII (3+x+y) (6+2*x+y) (3+x) 0 0 0 z := by
  have h := check_II (3+X+Y) (6+2*X+Y) (3+X) 0 0 0
    (by decide +kernel) hx hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem II_band2_1 (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirII (3+y) (7+2*y) (4+y) 1 0 0 z := by
  have h := check_II (3+Y) (7+2*Y) (4+Y) 1 0 0
    (by decide +kernel) (le_refl 0) hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem II_band2 (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirII (2+x+y) (6+3*x+2*y) (4+2*x+y) (2+x) 0 0 z := by
  have h := check_II (2+X+Y) (6+3*X+2*Y) (4+2*X+Y) (2+X) 0 0
    (by decide +kernel) hx hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

end Patterns.Weighted.ScoreThree
