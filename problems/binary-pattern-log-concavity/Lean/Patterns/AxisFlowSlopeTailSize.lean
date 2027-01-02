import Patterns.AxisFlowSlopeAdjacent

/-!
# Amplitude bounds in units of the standard deviation

The count and rate use the original scale. For the
move the factor p cancels against the change of scale
in the quartic.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

def slopeSize (u : ℝ) := 18*u^2+74+60*u

theorem slope_size (hu : 0 ≤ u) :
    18*u^2+74 ≤ slopeSize u ∧ 60*u ≤ slopeSize u ∧ 1 ≤ slopeSize u := by
  unfold slopeSize
  exact ⟨by linarith only [hu],by linarith only [sq_nonneg u],
    by linarith only [hu,sq_nonneg u]⟩

theorem SaddlePoint.line_size (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (hn : 0 ≤ t) (ht : (c.p:ℝ)*|t| ≤ 2)
    (hh : PhysicalPair c.p x z t U V) :
    saddleScale c*‖waveLine c.p x (arcPoint x t) (U-V)‖ ≤ slopeSize (waveSD c z x*t) := by
  have hu := mul_nonneg h.sd_pos.le hn
  have he := h.line_fit hr hk hn ht hh
  have hb := (norm_sub_norm_le _ _).trans he
  obtain ⟨ha,hg⟩ := h.gain_le hr hk
  rw [norm_mul,Complex.norm_of_nonneg (saddle_scale_pos c).le,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (mul_nonneg ha hu)] at hb
  rw [abs_of_nonneg hn] at ht
  linarith only [hb,hu,(slope_size hu).2.1,mul_le_mul_of_nonneg_right hg hu,
    mul_le_mul_of_nonneg_right ht hu]

theorem SaddlePoint.move_size (h : SaddlePoint c z x) (hn : 0 ≤ t) (o : ArcSide) :
    ‖waveMove o c x (arcPoint x t)‖ ≤ slopeSize (waveSD c z x*t)/slopeUnit c z x := by
  have hu := mul_nonneg h.sd_pos.le hn
  have hs := saddle_scale_pos c
  have hh := mark_move o h.center.1.1 t
  rw [abs_of_nonneg hn] at hh
  rw [waveMove,norm_mul,Complex.norm_of_nonneg (by positivity),le_div_iff₀ h.unit_pos]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) h.unit_pos.le).trans
  linarith only [hu,(slope_size hu).2.1,congrArg (fun v => v*t) h.unit_mul]

end Patterns.Weighted.AxisFlow
