import Patterns.AxisFlowCubicShift

/-!
# Quadratic model for the rate amplitude

Cancellation and the saddle variance identity convert
the combined remainder to a multiple of the standardized
frequency squared times the relative step.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem SaddlePoint.cubic_shift (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (o : ArcSide) (ht : 0 ≤ t) :
    ‖cubicError (↑(o.orient*slopeBeta c z x:ℝ)*(phaseUnit (o.orient*t)-1))
      (slopeBeta c z x) (o.orient*slopeBeta c z x) t‖ ≤
        ((c.p:ℝ)*t)*slopeSpread c z x*t^2 := by
  have hv := h.spread_pos
  obtain ⟨ha,hb⟩ := h.weight_le hr hk
  rw [slopeWeight,le_div_iff₀ hv,zero_mul] at ha
  rw [slopeWeight,div_le_iff₀ hv] at hb
  have hp : (1:ℝ) ≤ c.p := by exact_mod_cast c.hp
  apply (cubic_shift_bound o ha ht).trans
  linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ t^3),
    mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ slopeSpread c z x*t^3),
    show 0 ≤ slopeSpread c z x*t^3 by positivity]

theorem SaddlePoint.main_fit (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (o : ArcSide) (ht : 0 ≤ t) (hb : (c.p:ℝ)*|t| ≤ 2)
    (hh : PhysicalPair c.p x z t U V) :
    ‖waveMain o c z x (arcPoint x t) (U-V)-↑(slopeCurve o c z x*(waveSD c z x*t)^2:ℝ)‖ ≤
      11*((c.p:ℝ)*t)*(waveSD c z x*t)^2 := by
  have he : waveSD c z x^2=(slotsAt c:ℝ)*slopeSpread c z x := h.sd_square
  have hi : waveShift o c z x (arcPoint x t) =
      (↑(slotsAt c:ℝ):ℂ)*(↑(o.orient*slopeBeta c z x:ℝ)*(phaseUnit (o.orient*t)-1)) := by
    rw [waveShift,mark_phase o h.center.1.1,slopeBeta,Complex.ofReal_mul,mul_assoc]
  rw [waveMain,hi,h.cubic_curve,← Complex.ofReal_natCast,
    cubic_cancel _ _ _ (slopeBeta c z x),norm_mul,Complex.norm_of_nonneg (Nat.cast_nonneg _)]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (h.cubic_line_bound hr hk ht hb hh) (h.cubic_shift hr hk o ht)))
    (Nat.cast_nonneg _)).trans
  rw [mul_pow (waveSD c z x),he]
  exact le_of_eq (by ring)

end Patterns.Weighted.AxisFlow
