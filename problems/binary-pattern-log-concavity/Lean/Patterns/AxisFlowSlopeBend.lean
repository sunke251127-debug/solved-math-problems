import Patterns.AxisFlowSlopeTransport

/-!
# Bounds for the normalized quadratic coefficient

The loss and the width bound the positive part.
The nonnegative remainder controls the other sign.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem SaddlePoint.weight_le (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    0 ≤ slopeWeight c z x ∧ slopeWeight c z x ≤ 1/45 := by
  have hd := h.radial_data hr hk
  have hs := sq_pos_of_pos h.unit_pos
  have hp : (55:ℝ) ≤ c.p := by exact_mod_cast hr.1
  have ht := mul_pos (mul_pos (by linarith only [hp] : 0 < 2*(c.p:ℝ)) hd.pos) hs
  refine ⟨nonneg_of_mul_nonneg_left (hd.fixed_pos.le.trans h.weight_eq.ge) ht,?_⟩
  apply le_of_mul_le_mul_right _ ht
  rw [h.weight_eq]
  have hh : 45 ≤ 2*(c.p:ℝ)*radialLoss c.p x := by
    linarith only [mul_le_mul hp hd.loss_floor.le (by norm_num) (Nat.cast_nonneg _)]
  have hv := hd.fixed_var.trans_eq h.unit_var.symm
  linarith only [hv,mul_le_mul_of_nonneg_right hh hs.le]

theorem RadialData.quadratic_abs (h : RadialData a b q d e) (hq : 320*q ≤ radialFree a b) :
    |radialQuadratic a b q d e| ≤ 11/50*radialVar a b q d e := by
  rw [abs_le]
  constructor
  · have ht : 0 ≤ (a-b/2)*radialFixed a b q e/d :=
      div_nonneg (mul_nonneg (by linarith only [h.free,h.step]) h.fixed_pos.le) h.pos.le
    have hh := h.rem_le hq
    unfold radialRemainder at hh
    linarith only [ht,hh,h.variance_pos]
  apply h.quadratic_le.trans
  rw [div_le_iff₀ h.pos]
  linarith only [mul_le_mul h.narrow.le h.fixed_var h.fixed_pos.le (by norm_num),
    mul_le_mul_of_nonneg_right h.loss_floor.le h.variance_pos.le,h.variance_pos]

end Patterns.Weighted.AxisFlow
