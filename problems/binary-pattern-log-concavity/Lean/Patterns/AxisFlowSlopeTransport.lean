import Patterns.AxisFlowSlopeUnitWidth

/-!
# Two equivalent normalizations of the transport coefficient

Multiplying by the positive denominator recovers the
normalized fixed variance. This permits a comparison
with both the width and the full variance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem SaddlePoint.gain_eq (h : SaddlePoint c z x) :
    slopeGain c z x*(2*radialLoss c.p x*slopeUnit c z x) =
      radialFixed (width c.p x) (1/(c.p:ℝ)) (Density.geom (x^c.p)) (Density.share c.p x z) := by
  have hp : 0 < c.p := c.hp
  have hd := h.loss
  have hs := Real.sqrt_pos.mpr h.spread_pos
  rw [slopeGain,slopeUnit,slopeBeta,slopeMove,radial_fixed hp,radialLoss]
  field_simp <;> ring

theorem SaddlePoint.weight_eq (h : SaddlePoint c z x) :
    slopeWeight c z x*(2*(c.p:ℝ)*radialLoss c.p x*slopeUnit c z x^2) =
      radialFixed (width c.p x) (1/(c.p:ℝ)) (Density.geom (x^c.p)) (Density.share c.p x z) := by
  have hp : 0 < c.p := c.hp
  have hd := h.loss
  have hs := h.spread_pos
  rw [h.unit_sq,slopeWeight,slopeBeta,slopeMove,radial_fixed hp,radialLoss]
  field_simp <;> ring

theorem SaddlePoint.gain_le (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) : 0 ≤ slopeGain c z x ∧ slopeGain c z x ≤ 3/25 := by
  have hd := h.radial_data hr hk
  have hp := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hd.pos) h.unit_pos
  refine ⟨nonneg_of_mul_nonneg_left (hd.fixed_pos.le.trans h.gain_eq.ge) hp,?_⟩
  apply le_of_mul_le_mul_right _ hp
  rw [h.gain_eq]
  have ht := mul_le_mul hd.loss_floor.le (h.unit_width hr hk).1
    (mul_nonneg (by norm_num) hd.width_pos.le) hd.pos.le
  linarith only [ht,hd.fixed_le,hd.free_le,hd.width_pos,
    mul_le_mul_of_nonneg_right hd.narrow.le hd.width_pos.le]

end Patterns.Weighted.AxisFlow
