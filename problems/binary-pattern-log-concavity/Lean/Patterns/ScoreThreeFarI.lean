import Patterns.BoxOrient

/-!
# Direction I at score three, the remaining lengths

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

theorem I_band3_1 (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (3+y) (10+3*y) (7+2*y) (4+y) 1 0 0 z := by
  have h := check_I (3+Y) (10+3*Y) (7+2*Y) (4+Y) 1 0 0
    (by decide +kernel) (le_refl 0) hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem I_band3 (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (2+x+y) (8+4*x+3*y) (6+3*x+2*y) (4+2*x+y) (2+x) 0 0 z := by
  have h := check_I (2+X+Y) (8+4*X+3*Y) (6+3*X+2*Y) (4+2*X+Y) (2+X) 0 0
    (by decide +kernel) hx hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem I_band4_1 (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (2+y) (9+4*y) (7+3*y) (5+2*y) (3+y) 1 0 z := by
  have h := check_I (2+Y) (9+4*Y) (7+3*Y) (5+2*Y) (3+Y) 1 0
    (by decide +kernel) (le_refl 0) hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem I_band4 (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (2+x+y) (10+5*x+4*y) (8+4*x+3*y) (6+3*x+2*y)
      (4+2*x+y) (2+x) 0 z := by
  have h := check_I (2+X+Y) (10+5*X+4*Y) (8+4*X+3*Y) (6+3*X+2*Y)
      (4+2*X+Y) (2+X) 0
    (by decide +kernel) hx hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

theorem I_tail (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (2+y) (10+x+5*y) (8+x+4*y) (6+x+3*y)
      (4+x+2*y) (2+x+y) x z := by
  have h := check_I (2+Y) (10+X+5*Y) (8+X+4*Y) (6+X+3*Y)
      (4+X+2*Y) (2+X+Y) X
    (by decide +kernel) hx hy hz
  norm_num [value_add,value_mul,value_X,value_Y] at h
  repeat rw [value_num] at h
  norm_num at h
  exact h

end Patterns.Weighted.ScoreThree
