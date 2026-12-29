import Patterns.AxisFlowRadialProfile

/-!
# The inequalities supplied by a possible large-score obstruction

The algebraic argument uses the truncated variance,
the balance of the loss and the strict upper test
for the profile.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k r : ℕ} {c : Center} {x z a b q d e m v f s g w y u t : ℝ}

structure RadialData (a b q d e : ℝ) : Prop where
  step : 0 < b
  mesh : b ≤ 1/55
  free : b < a
  bound : a ≤ 1
  tail : 0 ≤ q
  balance : d = 1/2-a+q
  pos : 0 < d
  half : d ≤ 1/2
  share : 0 < e
  lt : e < 1
  tile : 0 ≤ radialTile a b q
  test : radialSpeed a d e^2 < 10073/10000*radialVar a b q d e

theorem SaddlePoint.radial_data (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    RadialData (width c.p x) (1/(c.p:ℝ)) (Density.geom (x^c.p))
      (radialLoss c.p x) (Density.share c.p x z) := by
  obtain ⟨hx,hu⟩ := h.center.1
  have hp : 0 < c.p := c.hp
  have ht : 0 < (c.p:ℝ) := Nat.cast_pos.mpr hp
  have hl : (55:ℝ) ≤ c.p := by exact_mod_cast hr.1
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hu h.weight
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) hl,?_,?_,?_,
    radial_loss hp x,div_pos h.loss ht,?_,he,hf,?_,
    radial_test hp hx hu h.weight (h.bell_flat hr hk (h.thin_exclude hr hk).le)⟩
  · exact div_lt_div_of_pos_right (lt_add_of_pos_right _ (Density.geom_pos hx hu)) ht
  · exact (div_le_one ht).mpr (h.geom_bound hr)
  · exact (Density.geom_pos (pow_pos hx c.p) (pow_lt_one₀ hx.le hu hp.ne')).le
  · rw [radialLoss,div_le_iff₀ ht,saddleLoss,Density.cost]
    linarith only [Density.mean_nonneg hp hx hu]
  have hv := Density.variance_nonneg hp hx hu
  rw [radial_tile hp] at hv
  exact nonneg_of_mul_nonneg_right hv (by positivity)

end Patterns.Weighted.AxisFlow
