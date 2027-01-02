import Patterns.AxisFlowCentralMixed

/-!
# Uniform coefficient bounds for the linear forms

The left coefficient has at most quadratic growth.
Only linear growth is needed on the right.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem CentralNear.left (h : CentralNear Y Z X u v) (w : WavePart) :
    ‖centralLeft w Y Z‖ ≤ 2*(1+u^2) ∧
    ‖centralLeft w Y Z-centralLeft w 1 X‖ ≤ 12*v*(1+u^2) := by
  have hn := h.band
  have hs := sq_nonneg u
  have ht := sq_nonneg (u-1/2)
  cases w with
  | mid =>
    simp only [centralLeft]
    constructor <;> linarith only [h.norm,h.delta,hn,hs,mul_nonneg hn hs]
  | curv =>
    simp only [centralLeft]
    constructor <;> linarith only [h.square.1,h.square.2,hn]
  | skew =>
    simp only [centralLeft]
    constructor <;> linarith only [h.mixed.1,h.mixed.2,ht,mul_nonneg hn ht,hn,mul_nonneg hn hs]

theorem CentralNear.right (h : CentralNear Y Z X u v) (w : WavePart) :
    ‖centralRight w Y Z‖ ≤ 2*(1+u) ∧
    ‖centralRight w Y Z-centralRight w 1 X‖ ≤ 8*v*(1+u) := by
  have hn := h.band
  have hu := h.coord
  cases w with
  | mid =>
    simp only [centralRight,sub_self,norm_zero]
    constructor <;> positivity
  | curv =>
    simp only [centralRight]
    rw [norm_neg,show -((Y+1)*Z/2)- -((1+1)*X/2) = -((Y+1)*Z/2-(1+1)*X/2) by ring,
      norm_neg]
    constructor <;> linarith only [h.mixed.1,h.mixed.2,hn]
  | skew =>
    simp only [centralRight]
    constructor <;> linarith only [h.sum.1,h.sum.2,hu,hn,mul_nonneg hn hu]

end Patterns.Weighted.AxisFlow
