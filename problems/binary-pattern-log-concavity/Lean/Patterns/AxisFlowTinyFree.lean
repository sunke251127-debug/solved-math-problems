import Patterns.AxisFlowTinyMoment

/-!
# A sharper estimate for the free geometric factor

The unbounded geometric contribution has a closed
denominator. Clearing it before expanding the phases
retains a coefficient just above one sixth.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_free_mass (hx : 0 < x) (hu : x < 1) (hg : Density.geom x ≤ 1) (ht : 0 ≤ t) :
    ‖(phaseGeo x t-1)*(1-arcPoint x t)+↑((1-x)*(t^2*phaseVar x)/2:ℝ)‖ ≤
      t/6*((1-x)*(t^2*phaseVar x)) := by
  have ha : (1-x)*Density.geom x=x := by
    rw [Density.geom,mul_div_cancel₀ _ (sub_pos.mpr hu).ne']
  have hp := Density.geom_pos hx hu
  have hh : (1-x)*(-Density.geom x*t)+x*(1*t)=0 := by
    linarith only [congrArg (fun a => a*t) ha]
  have hv : (1-x)*(-Density.geom x*t)^2+x*(1*t)^2 = (1-x)*(t^2*phaseVar x) := by
    unfold phaseVar
    linarith only [congrArg (fun a => a*t^2) ha]
  have hl : |-Density.geom x*t| ≤ t := by
    rw [abs_mul,abs_neg,abs_of_pos hp,abs_of_nonneg ht]
    exact mul_le_of_le_one_left ht hg
  have hw : |1*t| ≤ t := by rw [one_mul,abs_of_nonneg ht]
  have he := bell_average (sub_pos.mpr hu).le hx.le (by ring) hh (bell_scaled hl) (bell_scaled hw)
  rwa [← phase_geo_den hx hu,hv] at he

theorem tiny_free (hx : 0 < x) (hu : x ≤ 1/1000000000) (ht : 0 ≤ t) :
    ‖phaseGeo x t-1+↑(t^2*phaseVar x/2:ℝ)‖ ≤ 17/100*t*(t^2*phaseVar x) := by
  have hh : x < 1 := by linarith only [hu]
  have hg := (angle_geo_range hx (by linarith only [hu])).2.2
  have hv := outer_var_pos hx hh
  have hn := sub_pos.mpr hh
  have hm := norm_sub_le ((phaseGeo x t-1)*(1-arcPoint x t)+↑((1-x)*(t^2*phaseVar x)/2:ℝ))
    ((↑(t^2*phaseVar x/2:ℝ):ℂ)*(x:ℂ)*(phaseUnit t-1))
  rw [← bell_residual,norm_mul,norm_mul (↑(t^2*phaseVar x/2:ℝ)*(x:ℂ)),norm_mul,
    Complex.norm_of_nonneg (by positivity : 0 ≤ t^2*phaseVar x/2),Complex.norm_of_nonneg hx.le] at hm
  apply le_of_mul_le_mul_right _ hn
  apply (mul_le_mul_of_nonneg_left (wave_dist (arc_norm hx.le t)) (norm_nonneg _)).trans
  apply hm.trans
  have hl := phase_unit_le t
  rw [abs_of_nonneg ht] at hl
  linarith only [tiny_free_mass hx hh (by linarith only [hg]) ht,
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ t^2*phaseVar x/2*x),
    mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ t^3*phaseVar x),
    show 0 ≤ t^3*phaseVar x by positivity]

end Patterns.Weighted.AxisFlow
