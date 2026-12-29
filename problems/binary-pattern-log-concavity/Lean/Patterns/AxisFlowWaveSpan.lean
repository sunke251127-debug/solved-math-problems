import Patterns.AxisFlowWaveScaled
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# An explicit retained arc

Cut off the angle using the width of a single
geometric factor. When the prescription reaches
pi, keep the whole circle and incur zero error.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

open scoped Real

def waveSpan (x : ℝ) := min π (3*π*(1-x)/(8*Real.sqrt x))

theorem wave_span_pos (hx : 0 < x) (hu : x < 1) : 0 < waveSpan x := by
  have hw := sub_pos.mpr hu
  unfold waveSpan
  positivity

theorem wave_span_cut (hx : 0 < x) (hu : x < 1)
    (hp : 3*π*(1-x)/(8*Real.sqrt x) ≤ π) :
    waveCut x (waveSpan x) ≤ 4/5 := by
  have hv := wave_span_pos hx hu
  have hb : waveSpan x ≤ π := min_le_left _ _
  have hd := (sub_pos.mpr hu).trans_le (wave_dist (arc_norm hx.le (waveSpan x)))
  have hh : 4*x*(waveSpan x)^2/π^2 = 9/16*(1-x)^2 := by
    rw [waveSpan,min_eq_right hp,div_pow,mul_pow (8:ℝ),Real.sq_sqrt hx.le]
    field_simp <;> ring
  have hc := Real.cos_le_one_sub_mul_cos_sq ((abs_of_pos hv).le.trans hb)
  rw [waveCut,waveDecay,div_le_iff₀ hd]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,wave_dist_sq hx]
  have he : x*(2/π^2*waveSpan x^2) = 9/32*(1-x)^2 := by
    calc
      _ = (4*x*waveSpan x^2/π^2)/2 := by ring
      _ = _ := by rw [hh]; ring
  linarith only [he,mul_le_mul_of_nonneg_left hc hx.le]

theorem SaddlePoint.truncate (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide)
    (w : WavePart) (m : WaveMode) :
    10^12*waveSD c z x*‖waveOmission w m (h.panel d) c z (waveSpan x)‖ ≤
      3*waveMass c z x c.k := by
  have hx := h.center.1.1
  have hu := h.center.1.2
  rcases le_total (3*π*(1-x)/(8*Real.sqrt x)) π with he|he
  · exact h.tail_scaled hr d w m (wave_span_pos hx hu).le (min_le_left _ _)
      (wave_span_cut hx hu he)
  rw [waveSpan,min_eq_left he,waveOmission,arcScan,waveSlice,sub_self,norm_zero,mul_zero]
  exact mul_nonneg (by norm_num) (h.mass_pos _).le

end Patterns.Weighted.AxisFlow
