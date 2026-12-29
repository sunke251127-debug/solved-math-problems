import Patterns.AxisFlowRadialDifference

/-!
# A strict upper bound on the geometric width

For a small ordinary fraction, complete the square in
ed. Above one half, take the tangent at 7/20 and use
d ≥ 1/2 − a before minimizing the remaining quadratic.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k r : ℕ} {c : Center} {x z a b q d e m v f s g w y u t : ℝ}

theorem RadialData.low_share (h : RadialData a b q d e) (he : e ≤ 1/2) :
    a < 1/20 := by
  have hv : e*d ≤ 1/2 := (mul_le_of_le_one_left h.pos.le h.lt.le).trans h.half
  have hw : (e*d)^2 ≤ 1/4 := by
    linarith only [pow_le_pow_left₀ (mul_pos h.share h.pos).le hv 2]
  have hg := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hw)
  have ht := h.difference
  unfold radialDifference at ht
  linarith only [ht,hg,sq_nonneg (e*d-1/3)]

theorem RadialData.tangent (h : RadialData a b q d e) (he : 1/2 ≤ e) :
    (1+3/10*e-7/10*e^2)*a+51/400-209/400*e+7/20*e^2 ≤ radialDifference a d e := by
  have hd : 1/2-a ≤ d := by linarith only [h.balance,h.tail]
  have hc : 0 ≤ 7/10*e-3/10 := by linarith only [he]
  have hs := mul_nonneg (add_nonneg zero_le_one h.share.le) (sq_nonneg (e*d-7/20))
  unfold radialDifference
  linarith only [hs,mul_le_mul_of_nonneg_left hd (mul_nonneg hc h.share.le)]

theorem RadialData.narrow (h : RadialData a b q d e) : a < 9/100 := by
  rcases le_total e (1/2) with he|he
  · linarith only [h.low_share he]
  by_contra! ha
  have hc : 3/5 ≤ 1+3/10*e-7/10*e^2 := by
    linarith only [mul_nonneg (sub_pos.mpr h.lt).le
      (add_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg (by norm_num : (0:ℝ) ≤ 7) h.share.le))]
  linarith only [h.difference,h.tangent he,ha,sq_nonneg (1148*e-991),
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr ha)]

theorem RadialData.loss_floor (h : RadialData a b q d e) : 41/100 < d := by
  linarith only [h.narrow,h.balance,h.tail]

theorem SaddlePoint.radial_width_bound (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    width c.p x < 9/100 ∧ 41/100 < radialLoss c.p x :=
  ⟨(h.radial_data hr hk).narrow,(h.radial_data hr hk).loss_floor⟩

end Patterns.Weighted.AxisFlow
