import Patterns.AxisFlowCentralRead

/-!
# Linear model for the normalized move

The move normalization changes its initial scale
to the saddle standard deviation. The phase remainder
therefore costs at most half the product of the two
frequencies.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

variable {h : SaddlePoint c z x}

theorem BellWindow.move_fit (b : BellWindow h t A B) (o : ArcSide) :
    ‖centralMove o c z x t-Complex.I*↑(o.orient*(waveSD c z x*t))‖ ≤
      ((c.p:ℝ)*t)*(waveSD c z x*t)/2 := by
  have he : centralMove o c z x t =
      (waveSD c z x:ℂ)*(phaseUnit (o.orient*t)-1) := by
    rw [centralMove,waveMove,mark_phase o h.center.1.1,← mul_assoc,← Complex.ofReal_mul,
      ← mul_assoc,h.unit_mul]
  have ho : o.orient^2=1 := by rw [← sq_abs,o.abs_orient,one_pow]
  have hp : (1:ℝ) ≤ c.p := by exact_mod_cast c.hp
  have ht := phase_quad (o.orient*t)
  rw [mul_pow,ho,one_mul] at ht
  rw [he,show Complex.I*↑(o.orient*(waveSD c z x*t)) =
    (waveSD c z x:ℂ)*(Complex.I*↑(o.orient*t)) by push_cast; ring,← mul_sub,
    norm_mul,Complex.norm_of_nonneg h.sd_pos.le]
  linarith only [mul_le_mul_of_nonneg_left ht h.sd_pos.le,
    mul_le_mul_of_nonneg_right hp (mul_nonneg h.sd_pos.le (sq_nonneg t))]

theorem SaddlePoint.mass_norm (h : SaddlePoint c z x) (u : ℝ) :
    ‖(centralMass c z x u:ℂ)‖ ≤ bellWeight u := by
  have hh : 0 ≤ bellHeight (Density.share c.p x z) := by linarith only [h.height_range.1]
  have ht := (bell_weight u).1
  rw [centralMass,Complex.norm_of_nonneg (mul_nonneg hh ht.le)]
  exact (mul_le_of_le_one_left ht.le h.height_range.2).trans (bell_weight _).2

theorem central_imag (u : ℝ) : ‖Complex.I*(u:ℂ)‖ = |u| := by
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

end Patterns.Weighted.AxisFlow
