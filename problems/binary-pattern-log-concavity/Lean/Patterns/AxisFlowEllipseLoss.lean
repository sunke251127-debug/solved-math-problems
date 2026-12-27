import Patterns.AxisFlowEllipseSquare

/-!
# A loss that retains the full mixing variance

The estimate uses the imaginary part even when
the modulus of the ordinary characteristic function
is one. It holds for either root.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

theorem ellipse_compare (he : 0 < e) (hf : e < 1) (hv : 0 < v)
    (hh : (v-waveRatio e)^2 ≤ (1-waveRatio e)^2*v*u) : e*(1-u) ≤ 1-v := by
  have hq := wave_ratio_range he hf
  have hg := ellipse_ratio he
  have hz : (1-waveRatio e^2)*e = (1-waveRatio e)^2 := by
    linear_combination -(1-waveRatio e)*hg
  apply le_of_mul_le_mul_right _ hv
  apply le_of_mul_le_mul_left _ (show 0 < 1-waveRatio e^2 from
    sub_pos.mpr (pow_lt_one₀ hq.1.le hq.2 (by decide)))
  rw [← mul_assoc,← mul_assoc,hz]
  linarith only [hh,sq_nonneg (waveRatio e*(1-v))]

theorem ellipse_loss (he : 0 < e) (hf : e < 1) (hu : v ≤ 1)
    (h : v=x^2+y^2) (ha : (1-waveRatio e)*v*u=(v-waveRatio e)*x)
    (hb : (1-waveRatio e)*v*w=(v+waveRatio e)*y) :
    e*(1-(u^2+e^2*w^2)) ≤ 1-v := by
  obtain ⟨hq,hq'⟩ := wave_ratio_range he hf
  rcases le_total (waveRatio e^2) v with hl|hl
  · exact ellipse_compare he hf ((pow_pos hq 2).trans_le hl)
      (ellipse_coordinates he hf hl hu h ha hb)
  have hm : e ≤ 1-waveRatio e := by
    linarith only [ellipse_ratio he,mul_pos he hq]
  have hn : waveRatio e^2 ≤ waveRatio e := by
    linarith only [mul_le_mul_of_nonneg_right hq'.le hq.le]
  linarith only [hl,hm,hn,mul_nonneg he.le (show 0 ≤ u^2+e^2*w^2 by positivity)]

end Patterns.Weighted.AxisFlow
