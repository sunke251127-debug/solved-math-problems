import Patterns.AxisFlowBroadGeoMass

/-!
# Fourth order error of a geometric free step

Move the displaced factor of the denominator to the
right. Its product with the centered step can be
estimated without differentiating the infinite sum.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_geo_scalar (hx : 0 < x) (hh : x < 1) (hw : 1+Density.geom x ≤ (m:ℝ))
    (ht : 0 ≤ t) (hv : 0 ≤ v) :
    ((m:ℝ)*t)^2/24*((1-x)*v)+x*((m:ℝ)*t*v*t+v*t^2/4) ≤
      2*((m:ℝ)*t)^2*v*(1-x) := by
  have hn := (sub_pos.mpr hh).le
  have ha : x ≤ (1-x)*(m:ℝ) := by
    have he : (1-x)*Density.geom x=x := by
      rw [Density.geom,mul_div_cancel₀ _ (sub_pos.mpr hh).ne']
    linarith only [he,hn,mul_le_mul_of_nonneg_left hw hn]
  have hm : 1 ≤ (m:ℝ) := by linarith only [hw,Density.geom_pos hx hh]
  have h₁ := mul_le_mul_of_nonneg_right ha (show 0 ≤ (m:ℝ)*t^2*v by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hm (show 0 ≤ x*t^2*v by positivity)
  linarith only [h₁,h₂,show 0 ≤ (m:ℝ)^2*t^2*v*(1-x) by positivity]

theorem broad_geo_real (hx : 0 < x) (hh : x < 1) (hw : 1+Density.geom x ≤ (m:ℝ))
    (ht : 0 ≤ t) :
    |(phaseGeo x t-1+↑(t^2*phaseVar x/2:ℝ)).re| ≤ 2*((m:ℝ)*t)^2*(t^2*phaseVar x) := by
  have hn := sub_pos.mpr hh
  have hv := outer_var_pos hx hh
  have hm := phase_unit_le t
  rw [abs_of_nonneg ht] at hm
  have ha := broad_cross (by positivity) (bell_free hx hh hw ht) hm (broad_unit_quad t)
  apply le_of_mul_le_mul_right _ hn
  conv_lhs => rhs; rw [← abs_of_pos hn]
  rw [← abs_mul,← broad_mul_re,broad_geo_split,Complex.add_re,Complex.re_ofReal_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hx]
  exact (add_le_add (broad_geo_real_mass hx hh hw ht) (mul_le_mul_of_nonneg_left ha hx.le)).trans
    (broad_geo_scalar hx hh hw ht (by positivity))

end Patterns.Weighted.AxisFlow
