import Patterns.AxisFlowWaveSpread

/-!
# Omission error in standard deviation units

The estimate is uniform in both the actual
width and score. Its reference mass is the
positive real majorant before coefficient
extraction.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

open scoped Real

theorem SaddlePoint.scaled_width (h : SaddlePoint c z x) (hr : h.range) :
    waveSD c z x*((1-x)/(1+x)) ≤ 3*((c.k:ℝ)+3)^2 := by
  have hx := h.center.1.1
  have hu := h.center.1.2
  have ht := wave_width hr.1 hx hu (by positivity) (h.power hr)
  have he : (c.p:ℝ)*((1-x)/(1+x)) ≤ 12*((c.k:ℝ)+3) := by
    rw [Density.geom,← mul_div_assoc,le_div_iff₀ (sub_pos.mpr hu)] at ht
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hx,ht,Nat.cast_nonneg (α:=ℝ) c.k]
  linarith only [mul_le_mul_of_nonneg_right (h.sd_bound hr)
      (div_nonneg (sub_pos.mpr hu).le (by positivity : 0 ≤ 1+x)),
    mul_le_mul_of_nonneg_left he (show 0 ≤ (c.k:ℝ)+3 by positivity)]

theorem SaddlePoint.tail_scaled (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide)
    (w : WavePart) (m : WaveMode) (hv : 0 ≤ u) (hp : u ≤ π) (hq : waveCut x u ≤ 4/5) :
    10^12*waveSD c z x*‖waveOmission w m (h.panel d) c z u‖ ≤ 3*waveMass c z x c.k := by
  apply le_of_mul_le_mul_left _ (show 0 < ((c.k:ℝ)+3)^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left (h.tail_small hr d w m hv hp hq) h.sd_pos.le,
    mul_le_mul_of_nonneg_right (h.scaled_width hr) (h.mass_pos c.k).le]

end Patterns.Weighted.AxisFlow
