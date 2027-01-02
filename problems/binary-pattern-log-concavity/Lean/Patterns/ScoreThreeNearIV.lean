import Patterns.BoxOrient

/-!
# Direction IV at score three, the first two length bands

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

theorem IV_band1_2 (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirIV (7+y) (9+y) 2 0 0 0 z := by
  have h := check_IV (7+Y) (9+Y) 2 0 0 0
    (by decide +kernel) (le_refl 0) hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem IV_band1_3 (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirIV (6+y) (9+y) 3 0 0 0 z := by
  have h := check_IV (6+Y) (9+Y) 3 0 0 0
    (by decide +kernel) (le_refl 0) hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem IV_band1_4 (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirIV (5+y) (9+y) 4 0 0 0 z := by
  have h := check_IV (5+Y) (9+Y) 4 0 0 0
    (by decide +kernel) (le_refl 0) hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem IV_band1 (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirIV (5+x+y) (10+2*x+y) (5+x) 0 0 0 z := by
  have h := check_IV (5+X+Y) (10+2*X+Y) (5+X) 0 0 0
    (by decide +kernel) hx hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem IV_band2_1 (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirIV (4+y) (9+2*y) (5+y) 1 0 0 z := by
  have h := check_IV (4+Y) (9+2*Y) (5+Y) 1 0 0
    (by decide +kernel) (le_refl 0) hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem IV_band2_2 (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirIV (4+y) (10+2*y) (6+y) 2 0 0 z := by
  have h := check_IV (4+Y) (10+2*Y) (6+Y) 2 0 0
    (by decide +kernel) (le_refl 0) hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem IV_band2 (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirIV (3+x+y) (9+3*x+2*y) (6+2*x+y) (3+x) 0 0 z := by
  have h := check_IV (3+X+Y) (9+3*X+2*Y) (6+2*X+Y) (3+X) 0 0
    (by decide +kernel) hx hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

end Patterns.Weighted.ScoreThree
