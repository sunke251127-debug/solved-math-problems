import Patterns.AxisFlowCentralNeighbor

/-!
# The mixed coefficient of the reading

One mixed product occurs in both the curvature
and the skew coordinate. Its perturbation is linear
in each of the two frequencies.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem CentralNear.mixed (h : CentralNear Y Z X u v) :
    ‖(Y+1)*Z/2‖ ≤ 2*u ∧ ‖(Y+1)*Z/2-(1+1)*X/2‖ ≤ 8*v*u := by
  have hs : ‖Y+1‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_one]
    linarith only [h.norm]
  have hd : ‖Y+1-(1+1)‖ ≤ 2*v := by rw [add_sub_add_right_eq_sub]; exact h.delta
  constructor
  · rw [norm_div,norm_mul,Complex.norm_two]
    linarith only [mul_le_mul hs h.actual (norm_nonneg _) (by norm_num)]
  rw [← sub_div,norm_div,Complex.norm_two]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (central_product hs h.err hd h.ideal).trans_eq (by ring)

theorem CentralNear.square (h : CentralNear Y Z X u v) :
    ‖-Z^2/2‖ ≤ 2*u^2 ∧ ‖-Z^2/2- -X^2/2‖ ≤ 12*v*u^2 := by
  constructor
  · rw [norm_div,norm_neg,norm_pow,Complex.norm_two]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h.actual 2]
  rw [← sub_div,show -Z^2- -X^2= -(Z*Z-X*X) by ring,norm_div,norm_neg,Complex.norm_two]
  linarith only [central_product h.actual h.err h.err h.ideal]

theorem CentralNear.sum (h : CentralNear Y Z X u v) :
    ‖(Y^2+1)/2‖ ≤ 1 ∧ ‖(Y^2+1)/2-((1:ℂ)^2+1)/2‖ ≤ 2*v := by
  obtain ⟨ha,hb⟩ := mark_factors h.norm
  rw [← sub_div,one_pow,add_sub_add_right_eq_sub,norm_div,norm_div,Complex.norm_two]
  constructor <;> linarith only [ha,hb,h.delta]

end Patterns.Weighted.AxisFlow
