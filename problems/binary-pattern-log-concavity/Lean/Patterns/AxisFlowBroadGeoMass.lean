import Patterns.AxisFlowBroadTile

/-!
# Fourth order control before dividing the geometric step

After multiplication by the geometric denominator,
only two weighted displacements remain. Their
linear terms cancel.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_geo_real_mass (hx : 0 < x) (hu : x < 1) (hg : 1+Density.geom x ≤ (p:ℝ))
    (ht : 0 ≤ t) :
    |((phaseGeo x t-1)*(1-arcPoint x t)+↑((1-x)*(t^2*phaseVar x)/2:ℝ)).re| ≤
      ((p:ℝ)*t)^2/24*((1-x)*(t^2*phaseVar x)) := by
  have ha : (1-x)*Density.geom x=x := by
    rw [Density.geom,mul_div_cancel₀ _ (sub_pos.mpr hu).ne']
  have hp := Density.geom_pos hx hu
  have hh : (1-x)*(-Density.geom x*t)+x*(1*t)=0 := by
    linarith only [congrArg (fun a => a*t) ha]
  have hv : (1-x)*(-Density.geom x*t)^2+x*(1*t)^2 = (1-x)*(t^2*phaseVar x) := by
    unfold phaseVar
    linarith only [congrArg (fun a => a*t^2) ha]
  have hl : |-Density.geom x*t| ≤ (p:ℝ)*t := by
    rw [abs_mul,abs_neg,abs_of_pos hp,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (by linarith only [hg]) ht
  have hw : |1*t| ≤ (p:ℝ)*t := by
    rw [one_mul,abs_of_nonneg ht]
    exact le_mul_of_one_le_left ht (by linarith only [hg,hp])
  have he := broad_real_average (sub_pos.mpr hu).le hx.le (by ring) hh (broad_unit_real hl) (broad_unit_real hw)
  rwa [← phase_geo_den hx hu,hv] at he

theorem broad_geo_split (x t v : ℝ) :
    (phaseGeo x t-1+↑(v/2:ℝ))*(↑(1-x:ℝ):ℂ) =
      ((phaseGeo x t-1)*(1-arcPoint x t)+↑((1-x)*v/2:ℝ))+
        (x:ℂ)*((phaseGeo x t-1)*(phaseUnit t-1)) := by
  change (phaseGeo x t-1+↑(v/2:ℝ))*(↑(1-x:ℝ):ℂ) =
    ((phaseGeo x t-1)*(1-(x:ℂ)*phaseUnit t)+↑((1-x)*v/2:ℝ))+
      (x:ℂ)*((phaseGeo x t-1)*(phaseUnit t-1))
  push_cast
  ring

theorem broad_cross (hv : 0 ≤ v) (ha : ‖X-1+↑(v/2:ℝ)‖ ≤ a*v)
    (ht : ‖Y-1‖ ≤ t) (hr : |(Y-1).re| ≤ t^2/2) :
    |((X-1)*(Y-1)).re| ≤ a*v*t+v*t^2/4 := by
  rw [show (X-1)*(Y-1) = (X-1+↑(v/2:ℝ))*(Y-1)-(↑(v/2:ℝ):ℂ)*(Y-1) by ring,
    Complex.sub_re,Complex.re_ofReal_mul]
  apply (abs_sub_le _ 0 _).trans
  rw [sub_zero,zero_sub,abs_neg]
  apply (add_le_add (Complex.abs_re_le_norm _) le_rfl).trans
  rw [norm_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ v/2)]
  linarith only [mul_le_mul ha ht (norm_nonneg _) ((norm_nonneg _).trans ha),
    mul_le_mul_of_nonneg_left hr hv]

end Patterns.Weighted.AxisFlow
