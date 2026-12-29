import Patterns.AxisFlowRemoteRatio

/-!
# The first component has an absolute ceiling

Deflate the square of the word polynomial by the
square of the radius. At the chosen share, the endpoint
24/31 works for every activity from 1187800 on.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

def entryTest (z x : ℝ) :=
  4*z*x^53*(1-x)^2*(3493/4000)^2 - (1-(3493/4000)^2)*(1-x^55)^2

theorem entry_test (hz : 1187800 ≤ z) : 0 ≤ entryTest z (24/31) := by
  have h : 0 ≤ entryTest 1187800 (24/31) := by norm_num [entryTest]
  apply h.trans
  unfold entryTest
  exact sub_le_sub (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 4))
      (by positivity)) (sq_nonneg _)) (sq_nonneg _)) le_rfl

theorem entry_root (hz : 1187800 ≤ z) :
    ∃ x, 0 < x ∧ x ≤ 24/31 ∧ entryTest z x=0 := by
  have ht : entryTest z 0 < 0 := by norm_num [entryTest]
  have hc : Continuous (entryTest z) := by unfold entryTest; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 24/31) hc.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨ht.le,entry_test hz⟩)
  exact ⟨x,hx.1.lt_of_ne (fun h => ht.ne ((congrArg (entryTest z) h).trans he)),hx.2,he⟩

end Patterns.Weighted.AxisFlow
