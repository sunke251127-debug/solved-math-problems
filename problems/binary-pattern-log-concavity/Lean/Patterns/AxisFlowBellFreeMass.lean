import Patterns.AxisFlowBellCubic

/-!
# A centered two-point numerator for the geometric step

The exact denominator of the geometric series
avoids an infinite sum of third moments. Both
displacements in the numerator are at most
the pattern width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_free_mass (hx : 0 < x) (hu : x < 1) (hg : 1+Density.geom x ≤ (p:ℝ))
    (ht : 0 ≤ t) :
    ‖(phaseGeo x t-1)*(1-arcPoint x t)+↑((1-x)*(t^2*phaseVar x)/2:ℝ)‖ ≤
      (p:ℝ)*t/6*((1-x)*(t^2*phaseVar x)) := by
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
  have he := bell_average (sub_pos.mpr hu).le hx.le (by ring) hh (bell_scaled hl) (bell_scaled hw)
  rwa [← phase_geo_den hx hu,hv] at he

theorem bell_residual (x t w : ℝ) :
    (phaseGeo x t-1+↑(w/2:ℝ))*(1-arcPoint x t) =
      ((phaseGeo x t-1)*(1-arcPoint x t)+↑((1-x)*w/2:ℝ)) -
        (↑(w/2:ℝ):ℂ)*(x:ℂ)*(phaseUnit t-1) := by
  change (phaseGeo x t-1+↑(w/2:ℝ))*(1-(x:ℂ)*phaseUnit t) =
    ((phaseGeo x t-1)*(1-(x:ℂ)*phaseUnit t)+↑((1-x)*w/2:ℝ)) -
      (↑(w/2:ℝ):ℂ)*(x:ℂ)*(phaseUnit t-1)
  push_cast
  ring

end Patterns.Weighted.AxisFlow
