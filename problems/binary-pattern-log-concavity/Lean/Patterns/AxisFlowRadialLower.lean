import Patterns.AxisFlowRadialMinimum

/-!
# The predicted slope on the first contact range

Factor the speed-to-variance quotient before applying
the lower bound. No assumed lower bound on the profile
is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k r : ℕ} {c : Center} {x z a b q d e m v f s g w y u t : ℝ}

theorem radial_factor {A : ℝ} (hd : 0 < d) (hm : 0 < m) (hv : 0 < v) (a : ℝ) :
    m^2/v*A/(d*m)-m^2/v*(a*A/d)/v =
      (1-m^2/v*a/m)*(m/v)*(A/d) := by
  field_simp <;> ring

theorem RadialData.slope_lower (h : RadialData a b q d e) (hq : 320*q ≤ radialFree a b)
    (ha : 11/200 < a) (he : 1/2 < e) : 29/10000 < radialSlope a b q d e := by
  have hm := (one_le_div h.variance_pos).mpr h.var_speed
  have hf : 3/500 ≤ radialFixed a b q e/d := by
    rw [le_div_iff₀ h.pos]
    linarith only [h.fixed_floor hq ha he,h.half]
  have hl := mul_le_mul (h.ratio_div hq) hm zero_le_one
    (by linarith only [h.ratio_div hq])
  have hh := mul_le_mul hl hf (by norm_num) (by linarith only [hl])
  unfold radialSlope
  apply lt_of_lt_of_le _ (sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.quadratic_le h.ratio.1.le) h.variance_pos.le) _)
  unfold radialRatio
  rw [radial_factor h.pos h.speed_pos h.variance_pos]
  unfold radialRatio at hh
  linarith only [hh]

def saddlePrediction (c : Center) (z x : ℝ) :=
  radialSlope (width c.p x) (1/(c.p:ℝ)) (Density.geom (x^c.p))
    (radialLoss c.p x) (Density.share c.p x z)

theorem SaddlePoint.slope_prediction (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    saddlePrediction c z x < 33/200 ∧
      (z/(c.p:ℝ)^2 < 506 → 29/10000 < saddlePrediction c z x) := by
  have hd := h.radial_data hr hk
  have ht := h.radial_tail_bound hr hk
  refine ⟨hd.slope_upper ht,?_⟩
  intro hz
  obtain ⟨ha,he⟩ := h.radial_front hr hk hz
  exact hd.slope_lower ht ha he

end Patterns.Weighted.AxisFlow
