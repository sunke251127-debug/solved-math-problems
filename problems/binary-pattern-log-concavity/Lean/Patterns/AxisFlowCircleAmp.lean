import Patterns.AxisFlowCircleProfile

/-!
# Amplitude of a separated branch

Dividing by the positive boundary factor absorbs
the possible extra starting point. The signed
root difference costs at most a factor two.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem circle_boundary (c : Center) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (t : ℝ) (ha : ‖A‖ ≤ 1) : ‖(A+pulseBoundary c z x t)/(frameEdge c z x:ℂ)‖ ≤ 1 := by
  have hp : 0 < c.p := c.hp
  have he := zero_lt_one.trans_le (pulse_edge c hx hu hz)
  have hh : waveCut x t ≤ 1 := (wave_decay hu (arc_norm hx.le t)).2
  rw [norm_div,Complex.norm_of_nonneg he.le,div_le_one he]
  apply (norm_add_le _ _).trans
  rw [pulseBoundary,norm_mul,Complex.norm_natCast,phase_scale_norm hp hx hu hz,frameEdge]
  apply add_le_add ha
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hh)
    (wave_root_pos hp hx hu hz).le

theorem circle_amp (c : Center) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (t : ℝ) (ha : ‖A‖ ≤ 1) (hd : pulseGain c.p x z/2 ≤ ‖A-B‖) :
    ‖pulseAmp c z x t A B‖ ≤ 2 := by
  have hg := zero_lt_one.trans (pulse_gain (show 0 < c.p from c.hp) hx hu hz).1
  have hh : waveCut x t ≤ 1 := (wave_decay hu (arc_norm hx.le t)).2
  have hm : ‖(pulseGain c.p x z:ℂ)/(A-B)‖ ≤ 2 := by
    rw [norm_div,Complex.norm_of_nonneg hg.le,div_le_iff₀ ((half_pos hg).trans_le hd)]
    linarith only [hd]
  rw [pulseAmp,norm_mul,frame_clock_norm,mul_one,norm_mul,norm_pow,phase_free_norm hx hu]
  apply le_trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (wave_decay hu (arc_norm hx.le t)).1.le hh))
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (circle_boundary c hx hu hz t ha)).trans hm

end Patterns.Weighted.AxisFlow
