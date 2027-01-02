import Patterns.BoxOrient

/-!
# Direction I at score three, the first two length bands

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

theorem I_band1_1 (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (7+y) (8+y) 1 0 0 0 0 z := by
  have h := check_I (7+Y) (8+Y) 1 0 0 0 0
    (by decide +kernel) (le_refl 0) hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem I_band1_2 (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (6+y) (8+y) 2 0 0 0 0 z := by
  have h := check_I (6+Y) (8+Y) 2 0 0 0 0
    (by decide +kernel) (le_refl 0) hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem I_band1_3 (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (5+y) (8+y) 3 0 0 0 0 z := by
  have h := check_I (5+Y) (8+Y) 3 0 0 0 0
    (by decide +kernel) (le_refl 0) hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem I_band1 (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (4+x+y) (8+2*x+y) (4+x) 0 0 0 0 z := by
  have h := check_I (4+X+Y) (8+2*X+Y) (4+X) 0 0 0 0
    (by decide +kernel) hx hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem I_band2_1 (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (4+y) (9+2*y) (5+y) 1 0 0 0 z := by
  have h := check_I (4+Y) (9+2*Y) (5+Y) 1 0 0 0
    (by decide +kernel) (le_refl 0) hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem I_band2 (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (2+x+y) (6+3*x+2*y) (4+2*x+y) (2+x) 0 0 0 z := by
  have h := check_I (2+X+Y) (6+3*X+2*Y) (4+2*X+Y) (2+X) 0 0 0
    (by decide +kernel) hx hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

end Patterns.Weighted.ScoreThree
