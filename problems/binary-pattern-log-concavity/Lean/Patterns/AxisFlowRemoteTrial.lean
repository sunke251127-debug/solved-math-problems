import Patterns.AxisFlowCompactFloor

/-!
# A fixed comparison pattern for very high weights

At parameter 330 a radius at most four fifths
already realizes the share 19/20. The test is
polynomial, including at the zero endpoint.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

def remoteTest (z x : ℝ) := 1444*z*x^328*(1-x)^2-39*(1-x^330)^2

set_option maxRecDepth 4000 in
theorem remote_test (hz : 10^32 ≤ z) : 0 ≤ remoteTest z (4/5) := by
  have hh : 0 ≤ remoteTest (10^32) (4/5) := by
    rw [remoteTest,show (328:ℕ) = 82*4 by decide,show (330:ℕ) = 110*3 by decide,pow_mul,pow_mul]
    norm_num
  apply hh.trans
  unfold remoteTest
  exact sub_le_sub (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 1444)) (by positivity))
    (sq_nonneg _)) le_rfl

theorem remote_test_root (hz : 10^32 ≤ z) :
    ∃ x, 0 < x ∧ x ≤ 4/5 ∧ remoteTest z x=0 := by
  have ht : remoteTest z 0 < 0 := by norm_num [remoteTest]
  have hc : Continuous (remoteTest z) := by unfold remoteTest; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 4/5) hc.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨ht.le,remote_test hz⟩)
  exact ⟨x,hx.1.lt_of_ne (fun h => ht.ne ((congrArg (remoteTest z) h).trans he)),hx.2,he⟩

end Patterns.Weighted.AxisFlow
