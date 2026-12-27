import Patterns.AxisFlowWaveFifth

/-!
# A uniform error at attenuation four fifths

After paying for the envelope, two powers of
the shifted score remain. They make the bound
uniform after scaling by the standard deviation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

open scoped Real

theorem SaddlePoint.tail_budget (h : SaddlePoint c z x) (hr : h.range) (m : WaveMode)
    (hq : waveCut x u ≤ 4/5) :
    10^12*((c.k:ℝ)+3)^2*(waveEnvelope m c z x*waveCut x u^(c.k-3)) ≤
      waveMass c z x c.k := by
  have hv := h.mass_pos c.k
  have hw : 0 < waveCut x u := (wave_decay h.center.1.2 (arc_norm h.center.1.1.le u)).1
  have hh := mul_le_mul (h.envelope_le m) (pow_le_pow_left₀ hw.le hq (c.k-3))
    (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 10^12*((c.k:ℝ)+3)^2)).trans
  linarith only [mul_le_mul_of_nonneg_right (wave_fifth hr.2.1) hv.le]

theorem SaddlePoint.tail_small (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide)
    (w : WavePart) (m : WaveMode) (hv : 0 ≤ u) (hp : u ≤ π) (hq : waveCut x u ≤ 4/5) :
    10^12*((c.k:ℝ)+3)^2*‖waveOmission w m (h.panel d) c z u‖ ≤
      waveMass c z x c.k*((1-x)/(1+x)) := by
  have hx := h.center.1.1
  have hh := div_nonneg (sub_pos.mpr h.center.1.2).le (by positivity : 0 ≤ 1+x)
  apply (mul_le_mul_of_nonneg_left (h.tail hr d w m hv hp)
    (by positivity : 0 ≤ 10^12*((c.k:ℝ)+3)^2)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.tail_budget hr m hq) hh

end Patterns.Weighted.AxisFlow
