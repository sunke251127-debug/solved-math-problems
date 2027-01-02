import Patterns.AxisFlowFarProduct

/-!
# Secondary-root decay with a variable Gaussian rate

Use the exact product and the real-part estimate
on the first root. The allowable decay coefficient
approaches one half at the origin.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem FarShort.second (h : FarShort P K c z x b) (ht : 0 ≤ t)
    (hl : 164*t ≤ 1/20) (hq : PhasePair c.p x (Density.share c.p x z) t A B)
    (hd : 0 ≤ d) (hc : d+11*(164*t)^2+4/10^8 ≤ 1/2) :
    ‖B‖ ≤ waveRatio (Density.share c.p x z)*(1-d*(t^2*
      Density.spread c.p x (Density.share c.p x z))) := by
  obtain ⟨hx,hy⟩ := h.data.center.1
  have hp : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hy h.data.weight
  have hr := (wave_ratio_range he hf).1
  have hm : (↑(164:ℕ):ℝ)*t ≤ 1/20 := by push_cast; exact hl
  have ha := h.band.small_angle hm ht
  have hv := mul_nonneg (sq_nonneg t) (Density.spread_pos hp hx hy he hf).le
  have hu := h.band.root ht hm hq
  have hh := (abs_le.mp hu.2).1
  rw [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re] at hh
  push_cast at hh
  have hA : 1-(t^2*Density.spread c.p x (Density.share c.p x z))/2-
      9*(164*t)^2*(t^2*Density.spread c.p x (Density.share c.p x z)) ≤ ‖A‖ := by
    linarith only [hh,(le_abs_self A.re).trans (Complex.abs_re_le_norm A)]
  have hB := mul_le_mul_of_nonneg_left (far_cut_quad hx hy h.speed_bounds.1 t) hr.le
  rw [← far_product hx hy he hf hq] at hB
  refine far_factor hr.le (sq_nonneg _) ?_ hv ha ?_ ?_ hd hc hA hB
  · linarith only [pow_le_pow_left₀ (by positivity) hl 2]
  · linarith only [mul_le_mul_of_nonneg_right h.variances.1 (sq_nonneg t)]
  linarith only [mul_le_mul_of_nonneg_right h.variances.2 (sq_nonneg t)]

end Patterns.Weighted.AxisFlow
