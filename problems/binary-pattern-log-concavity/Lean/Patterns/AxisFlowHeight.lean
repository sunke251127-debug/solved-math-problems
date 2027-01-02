import Patterns.AxisFlowSpeed
import Patterns.AxisFlowIntercept

/-!
# The actual intercept of the affine gap

The estimate uses the three constant coefficients and is
strict, including when the upper score is just supported.
The score and length parameters are still arbitrary.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Recovery

variable {c : Center} {v : ℕ}

theorem height (h : Space.Strip c 0 v) (hp : 8 ≤ c.p) :
    1 + 4*(c.k:ℝ)*((c.k:ℝ)+4)/(((c.k:ℝ)+3)*((room c v:ℝ)+3)) < c.gap 0 := by
  have hk := small_score h
  have hb : 4 ≤ room c v := by unfold room; omega
  have ht := total_cases c
  have hT : 2 ≤ Recovery.total c := by omega
  have hl : Space.atMost c (c.k-1) 1 := h.left.1
  unfold Center.gap
  rw [Permanent.linear hl le_rfl,zero_mul,add_zero,Permanent.fixed h.center.1.bound le_rfl,
    Permanent.fixed h.right.1 le_rfl,base_left h,base_middle h,base_right h,
    real_ratio hT (show 2 ≤ room c v by omega)]
  apply intercept (by exact_mod_cast hk) (by exact_mod_cast hb)
  rcases ht with ht|ht
  · left; exact_mod_cast ht
  right; exact_mod_cast ht

end Patterns.Weighted.AxisFlow
