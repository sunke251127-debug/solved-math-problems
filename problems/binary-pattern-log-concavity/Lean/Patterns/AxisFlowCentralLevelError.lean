import Patterns.AxisFlowCentralCost

/-!
# Level error for each mode

Count uses just the leading power. Move adds a
linear factor, and the rate adds a quadratic factor
and the remainder from the boundary.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem central_level_error {L M H E : ℂ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hl : ‖L‖ ≤ 2*w) (hd : ‖L-X‖ ≤ (9*u^2+8)*v*w)
    (hm : ‖M-Y‖ ≤ v*u/2) (hy : ‖Y‖ ≤ u)
    (hh : ‖H-Z‖ ≤ 11*v*u^2) (hz : ‖Z‖ ≤ u^2/8) (he : ‖E‖ ≤ 32*v*w) (m : WaveMode) :
    ‖centralF m L M H E-centralF m X Y Z 0‖ ≤ levelCost u*v*w := by
  obtain ⟨ha,hb,hc⟩ := central_level_cost hu
  have hn := mul_nonneg hv hw
  cases m with
  | count =>
    exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hv) hw)
  | move =>
    apply (central_product hl hm hd hy).trans
    linarith only [mul_le_mul_of_nonneg_right hb hn]
  | rate =>
    rw [centralF,centralF,add_zero,add_sub_right_comm]
    apply (norm_add_le _ _).trans
    linarith only [central_product hl hh hd hz,he,mul_le_mul_of_nonneg_right hc hn]

theorem central_step_error {L R : ℂ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hl : ‖L‖ ≤ 2*w) (hd : ‖L-X‖ ≤ (9*u^2+8)*v*w)
    (hr : ‖R-Y‖ ≤ 15*v*u) (hy : ‖Y‖ ≤ 3/25*u) (m : WaveMode) :
    ‖centralJ m L R-centralJ m X Y‖ ≤ stepCost u*u*v*w := by
  have hs : 0 ≤ stepCost u*u*v*w := by unfold stepCost; positivity
  cases m with
  | count | move => simpa only [centralJ,sub_zero,norm_zero] using hs
  | rate =>
    apply (central_product hl hr hd hy).trans
    linarith only [mul_le_mul_of_nonneg_right (central_step_cost hu) (mul_nonneg hv hw)]

end Patterns.Weighted.AxisFlow
