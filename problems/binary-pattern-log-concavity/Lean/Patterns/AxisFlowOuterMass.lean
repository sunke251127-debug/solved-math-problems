import Patterns.AxisFlowOuterFast

/-!
# Paying for all nine amplitudes at one angle

An inequality for a single nonnegative power
suffices for the tail. The angle need not be
the original cutoff of the wave.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem SaddlePoint.outer_mass (h : SaddlePoint c z x) (m : WaveMode)
    (hq : OuterSmall c.k (waveCut x t)) :
    10^12*((c.k:ℝ)+3)^2*(waveEnvelope m c z x*waveCut x t^(c.k-3)) ≤
      waveMass c z x c.k := by
  have hv := h.mass_pos c.k
  have hw : 0 < waveCut x t := (wave_decay h.center.1.2 (arc_norm h.center.1.1.le t)).1
  have hh := mul_le_mul_of_nonneg_right (h.envelope_le m)
    (pow_nonneg hw.le (c.k-3))
  unfold OuterSmall at hq
  linarith only [mul_le_mul_of_nonneg_right hq hv.le,
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 10^12*((c.k:ℝ)+3)^2)]

theorem SaddlePoint.outer_omission (h : SaddlePoint c z x) (hr : h.range)
    (ht : 0 ≤ t) (hu : t ≤ π) (hq : OuterSmall c.k (waveCut x t))
    (d : ArcSide) (m : WaveMode) (w : WavePart) :
    10^12*waveSD c z x*‖waveOmission w m (h.panel d) c z t‖ ≤ 3*waveMass c z x c.k := by
  have hx := h.center.1.1
  have hg := div_nonneg (sub_pos.mpr h.center.1.2).le (by positivity : 0 ≤ 1+x)
  have hh := mul_le_mul_of_nonneg_left (h.tail hr d w m ht hu)
    (by positivity : 0 ≤ 10^12*((c.k:ℝ)+3)^2)
  rw [← mul_assoc (10^12*((c.k:ℝ)+3)^2)] at hh
  have hv := hh.trans (mul_le_mul_of_nonneg_right (h.outer_mass m hq) hg)
  apply le_of_mul_le_mul_left _ (show 0 < ((c.k:ℝ)+3)^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hv h.sd_pos.le,
    mul_le_mul_of_nonneg_right (h.scaled_width hr) (h.mass_pos c.k).le]

end Patterns.Weighted.AxisFlow
