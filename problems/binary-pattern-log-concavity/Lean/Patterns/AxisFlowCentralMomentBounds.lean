import Patterns.AxisFlowCentralMoments

/-!
# Bounds for the endpoint coefficients

The same limits used in the quartic comparison are
enough for the two derivative terms.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Filter MeasureTheory

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ} {f φ : ℝ → ℝ}

open scoped Real

theorem SaddlePoint.moment_limits (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (i : WavePart) (m : WaveMode) (o : ArcSide) :
    |centralSecond i m o c z x| ≤ 2 ∧ |centralFourth i m o c z x| ≤ 2 := by
  have hd := h.curve_le hr hk o
  obtain ⟨ha,hb⟩ := h.gain_le hr hk
  obtain ⟨hc,ht,hi⟩ := slope_limits h.drift_pos.le (h.drift_le hr hk) ha hb hd o.abs_orient
  have hf := hc.mul (show AbsBound (slopeCurve o c z x) (1/8) from hd)
  unfold AbsBound at hc ht hi hf
  cases i <;> cases m <;>
    simp only [centralSecond,centralFourth,WavePart.read,slopeModel,abs_zero] <;>
    constructor <;> linarith only [hd,hc,ht,hi,hf]

theorem central_gaussian_continuous (e a b d : ℝ) :
    Continuous (centralGaussian e a b d) := by
  unfold centralGaussian bellModel
  fun_prop

theorem central_endpoint : bellModel 10 ≤ 1/10^15 := by
  have he : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hh : (10:ℝ)^15 ≤ Real.exp (10^2/2) := by
    apply le_trans (by norm_num : (10:ℝ)^15 ≤ 2^50)
    apply (pow_le_pow_left₀ (by norm_num) he 50).trans
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
  rw [bellModel,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hh

end Patterns.Weighted.AxisFlow
