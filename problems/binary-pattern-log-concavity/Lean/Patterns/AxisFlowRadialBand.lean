import Patterns.AxisFlowRadialFront

/-!
# Location of a contact with activity below 506

In this range the width stays away from zero.
The small-share estimate then gives the stronger
lower bound of one half.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k r : ℕ} {c : Center} {x z a b q d e m v f s g w y u t : ℝ}

theorem SaddlePoint.radial_activity_bound (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    19/10*width c.p x^4 ≤ z/(c.p:ℝ)^2*x^(c.p-2) := by
  obtain ⟨hx,hu⟩ := h.center.1
  have hd := h.radial_data hr hk
  have hp := hr.1
  have hh := radial_power_cut hp hx hu hd.narrow
  have hv := hd.free_le.trans (pow_le_one₀ hd.width_pos.le hd.bound (n:=2))
  have hl : 99/100 ≤ 1-x^c.p := by linarith only [hh,hv]
  have hs := hd.rest (h.radial_tail_bound hr hk)
  have he := mul_le_mul_of_nonneg_right hs (sq_nonneg (width c.p x))
  have ht := mul_le_mul he (pow_le_pow_left₀ (by norm_num) hl 2) (by norm_num)
    (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hd.share.le hd.lt.le)) (sq_nonneg _))
  rw [← radial_activity (by omega : 2 ≤ c.p) hx h.weight] at ht
  have hz := h.weight
  have hm := mul_le_of_le_one_right (by positivity : 0 ≤ 4*(z/(c.p:ℝ)^2)*x^(c.p-2))
    (pow_le_one₀ hd.share.le hd.lt.le (n:=2))
  linarith only [ht,hm,sq_nonneg (width c.p x^2)]

theorem SaddlePoint.radial_front (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (hz : z/(c.p:ℝ)^2 < 506) :
    11/200 < width c.p x ∧ 1/2 < Density.share c.p x z := by
  have ha : 11/200 < width c.p x := by
    by_contra! hh
    linarith only [h.radial_activity_bound hr hk,radial_front_power hr.1 h.center.1.1 h.center.1.2 hh,
      mul_lt_mul_of_pos_right hz (pow_pos h.center.1.1 (c.p-2)),pow_pos h.center.1.1 (c.p-2)]
  refine ⟨ha,?_⟩
  by_contra! he
  linarith only [ha,(h.radial_data hr hk).low_share he]

theorem SaddlePoint.radial_range (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    width c.p x < 9/100 ∧ 41/100 < radialLoss c.p x ∧
      (z/(c.p:ℝ)^2 < 506 → 11/200 < width c.p x ∧ 1/2 < Density.share c.p x z) :=
  ⟨(h.radial_width_bound hr hk).1,(h.radial_width_bound hr hk).2,h.radial_front hr hk⟩

end Patterns.Weighted.AxisFlow
