import Patterns.AxisFlowSlopeObstruction

/-!
# An absolute error for the scaled step coefficient

Multiplying the linear remainder by the square root
of the slot count leaves one power of the frequency.
This estimate is valid throughout the angular sector.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem SaddlePoint.standard_width (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (ht : 0 ≤ t) :
    waveSD c z x*t ≤ ((c.p:ℝ)*t)*saddleScale c := by
  rw [← h.unit_mul]
  linarith only [mul_le_mul_of_nonneg_right ((h.unit_width hr hk).2.trans (by norm_num :
    (13:ℝ)/25 ≤ 1)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg c.p) ht) (saddle_scale_pos c).le)]

theorem SaddlePoint.line_fit (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (hn : 0 ≤ t) (ht : (c.p:ℝ)*|t| ≤ 2)
    (hh : PhysicalPair c.p x z t U V) :
    ‖(saddleScale c:ℂ)*waveLine c.p x (arcPoint x t) (U-V)-
      Complex.I*↑(-(slopeGain c z x*(waveSD c z x*t)))‖ ≤
      15*((c.p:ℝ)*t)*(waveSD c z x*t) := by
  have hl := saddle_scale_pos c
  have he := (h.line_control hr ht hh).error
  have hu := mul_nonneg h.sd_pos.le hn
  rw [h.gain_mul]
  rw [show Complex.I*↑(-(saddleScale c*(slopeBeta c z x*t))) =
      (saddleScale c:ℂ)*(Complex.I*t*↑(-slopeMove c.p x (Density.share c.p x z))) by
        unfold slopeBeta; push_cast; ring,← mul_sub,norm_mul,Complex.norm_of_nonneg hl.le]
  apply (mul_le_mul_of_nonneg_left he hl.le).trans
  apply le_of_mul_le_mul_left _ hl
  have hw := h.sd_square
  linarith only [congrArg (fun u : ℝ => u*t^2) hw,
    congrArg (fun u : ℝ => u*Density.spread c.p x (Density.share c.p x z)*t^2) (saddle_scale_sq c),
    mul_le_mul_of_nonneg_right (h.standard_width hr hk hn) hu]

end Patterns.Weighted.AxisFlow
