import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Opposite-side charges, the small-set case and the final deletion test.
All comparisons are over the reals. -/
namespace Screening.Transition

theorem far_budget {C t : ℝ} (ht : 0 ≤ t) (h : 16*t ≤ C) :
    8*t*C+32*t^2 ≤ (C-3*t)^2 := by
  linarith only [sq_nonneg (C-16*t),mul_le_mul_of_nonneg_left h ht,sq_nonneg t]

theorem opposite {C t z w : ℝ} (ht : 0 ≤ t) (h : 16*t ≤ C) (hw : C-3*t ≤ -2*w) :
    4*t*(C/2+t+z) ≤ z^2+w^2 := by
  have hl : 0 ≤ C-3*t := by linarith only [ht,h]
  linarith only [sq_nonneg (z-2*t),mul_self_le_mul_self hl hw,far_budget ht h]

theorem enough_for_small {C t : ℝ} (ht : 6 ≤ t) (h : 16*t ≤ C)
    (hs : 5*t^2/24+8*t ≤ C) :
    4*(t^3+t^2+t) ≤ (C-3*t)^2 := by
  have p : 0 ≤ t := by linarith only [ht]
  rcases le_total t 25 with k|k
  · have f : 13*t ≤ C-3*t := by linarith only [h]
    linarith only [mul_self_le_mul_self (by linarith only [p]) f,
      mul_le_mul_of_nonneg_right k (sq_nonneg t),mul_le_mul_of_nonneg_right ht p,p]
  have u : 5*t^2/24+5*t ≤ C-3*t := by linarith only [hs]
  have v : 0 ≤ 5*t^2/24+5*t := by linarith only [p,sq_nonneg t]
  linarith only [mul_self_le_mul_self v u,sq_nonneg (5*t^2/24-5*t),
    mul_le_mul_of_nonneg_right k (sq_nonneg t),mul_le_mul_of_nonneg_right k p,p]

theorem small_finish {C t P N : ℝ} (ht : 6 ≤ t) (h : 16*t ≤ C)
    (hs : 5*t^2/24+8*t ≤ C) (hp : 4*P ≤ t^2)
    (hb : N ≤ t+t*C^2/4+t*P/4+t^3/4-(C-3*t)^2/16) :
    N ≤ t+t*C^2/4+(t-4)*t^2/16-t/4 := by
  linarith only [enough_for_small ht h hs,hb,
    mul_le_mul_of_nonneg_left hp (show 0 ≤ t by linarith)]

theorem deletion {C t : ℝ} (ht : 3 ≤ t) (h : 16*t ≤ C) :
    0 ≤ C^2-(2*t+6)*C-10*t+25 := by
  have e := mul_le_mul_of_nonneg_right ht (show 0 ≤ t by linarith)
  have f := mul_le_mul_of_nonneg_left h (show 0 ≤ 30*t-6 by linarith)
  linarith only [sq_nonneg (C-16*t),e,f,ht]

end Screening.Transition
