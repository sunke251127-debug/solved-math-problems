import Patterns.AxisFlowCentralLevelError

/-!
# Norms of the unintegrated model amplitudes

The linear and quadratic factors are controlled by
the normalized drift, gain and bend bounds. The total
mass stays below the damping function.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

variable {h : SaddlePoint c z x}

theorem central_move_norm (o : ArcSide) (hu : 0 ≤ u) :
    ‖Complex.I*↑(o.orient*u)‖ ≤ u := by
  rw [central_imag,abs_mul,o.abs_orient,one_mul,abs_of_nonneg hu]

theorem SaddlePoint.model_bend (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (o : ArcSide) (u : ℝ) :
    ‖(↑(slopeCurve o c z x*u^2):ℂ)‖ ≤ u^2/8 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg u)]
  exact (mul_le_mul_of_nonneg_right (h.curve_le hr hk o) (sq_nonneg u)).trans_eq (by ring)

theorem SaddlePoint.model_gain (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (hu : 0 ≤ u) :
    ‖Complex.I*↑(-(slopeGain c z x*u))‖ ≤ 3/25*u := by
  obtain ⟨ha,hb⟩ := h.gain_le hr hk
  rw [central_imag,abs_neg,abs_of_nonneg (mul_nonneg ha hu)]
  exact mul_le_mul_of_nonneg_right hb hu

theorem SaddlePoint.model_size (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (hu : 0 ≤ u) (m : WaveMode) (o : ArcSide) :
    ‖modelLevel m o c z x u‖ ≤ (1+u^2)*bellWeight u ∧
    ‖modelStep m c z x u‖ ≤ u*bellWeight u := by
  have hw := ((bell_weight u).1.trans_le (bell_weight _).2).le
  have hl := h.mass_norm u
  have hh := h.model_bend hr hk o u
  have hj := h.model_gain hr hk hu
  cases m <;> simp only [modelLevel,modelStep,centralF,centralJ,add_zero,norm_zero]
  · exact ⟨hl.trans (le_mul_of_one_le_left hw (by linarith only [sq_nonneg u])),mul_nonneg hu hw⟩
  · rw [norm_mul,mul_comm (1+u^2)]
    exact ⟨mul_le_mul hl ((central_move_norm o hu).trans (by linarith only [sq_nonneg (u-1/2)]))
      (norm_nonneg _) hw,mul_nonneg hu hw⟩
  rw [norm_mul,norm_mul,mul_comm (1+u^2),mul_comm u]
  exact ⟨mul_le_mul hl (hh.trans (by linarith only [sq_nonneg u])) (norm_nonneg _) hw,
    mul_le_mul hl (hj.trans (by linarith only [hu])) (norm_nonneg _) hw⟩

end Patterns.Weighted.AxisFlow
