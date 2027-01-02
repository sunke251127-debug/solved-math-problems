import Patterns.AxisFlowSlopeBend

/-!
# Uniform bounds for the curvature coefficient on both sides

Only the sign of the shift depends on the side.
The move term in the quartic gets the same estimate
on either side.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem ArcSide.abs_orient (o : ArcSide) : |o.orient| = 1 := by
  cases o <;> norm_num [orient]

theorem SaddlePoint.bend_le (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    |slopeBend c z x| ≤ 11/50*slopeSpread c z x := by
  have hp : 0 < c.p := c.hp
  rw [slopeBend,abs_mul,abs_of_nonneg (sq_nonneg _),slopeSpread,radial_var hp,
    mul_left_comm (11/50:ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((h.radial_data hr hk).quadratic_abs (h.radial_tail_bound hr hk)) (sq_nonneg _)

theorem SaddlePoint.curve_le (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (o : ArcSide) :
    |slopeCurve o c z x| ≤ 1/8 := by
  have hv := h.spread_pos
  obtain ⟨ha,hb⟩ := h.weight_le hr hk
  rw [slopeWeight,div_le_iff₀ hv] at hb
  have hn : 0 ≤ slopeBeta c z x := by
    rw [← div_mul_cancel₀ (slopeBeta c z x) hv.ne']
    exact mul_nonneg ha hv.le
  rw [slopeCurve,abs_div,abs_of_pos (by positivity : 0 < 2*slopeSpread c z x),
    div_le_iff₀ (by positivity)]
  rw [sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul,o.abs_orient,abs_of_nonneg hn]
  linarith only [h.bend_le hr hk,hb,hv]

end Patterns.Weighted.AxisFlow
