import Patterns.AxisFlowCubicLineBound

/-!
# The signed phase shift

For either orientation the leading coefficient of the
shift is positive. Its second coefficient changes sign.
The linear part therefore cancels the line exactly.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem cubic_shift_eq (o : ArcSide) (b t : ℝ) :
    cubicError (↑(o.orient*b : ℝ)*(phaseUnit (o.orient*t)-1)) b (o.orient*b) t =
      ↑(o.orient*b : ℝ)*bellRem (phaseUnit (o.orient*t)) (o.orient*t) ((o.orient*t)^2) := by
  unfold cubicError bellRem
  cases o <;> simp only [ArcSide.orient] <;> push_cast <;> ring

theorem cubic_shift_bound (o : ArcSide) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    ‖cubicError (↑(o.orient*b : ℝ)*(phaseUnit (o.orient*t)-1)) b (o.orient*b) t‖ ≤
      t^3/6*b := by
  have he := bell_unit (o.orient*t)
  rw [abs_mul,o.abs_orient,one_mul,abs_of_nonneg ht] at he
  rw [cubic_shift_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,o.abs_orient,
    one_mul,abs_of_nonneg hb,mul_comm (t^3/6)]
  exact mul_le_mul_of_nonneg_left he hb

theorem cubic_cancel (X Y : ℂ) (s b a w t : ℝ) :
    (s:ℂ)*X+(s:ℂ)*Y-↑(s*((a-w)*t^2/2):ℝ) =
      ↑s*(cubicError X (-b) (-a) t+cubicError Y b w t) := by
  unfold cubicError
  push_cast
  ring

theorem SaddlePoint.cubic_curve (h : SaddlePoint c z x) (o : ArcSide) (t : ℝ) :
    slopeCurve o c z x*(waveSD c z x*t)^2 =
      (slotsAt c:ℝ)*((slopeBend c z x-o.orient*slopeBeta c z x)*t^2/2) := by
  have hv := h.spread_pos
  have he : waveSD c z x^2=(slotsAt c:ℝ)*slopeSpread c z x := h.sd_square
  rw [slopeCurve,mul_pow,he]
  field_simp <;> ring

end Patterns.Weighted.AxisFlow
