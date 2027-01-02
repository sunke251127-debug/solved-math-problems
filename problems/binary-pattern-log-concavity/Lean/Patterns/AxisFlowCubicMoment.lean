import Patterns.AxisFlowCubicStep

/-!
# Third centered moment of the ordinary step

After centering, the truncation contributes the third
geometric cumulant at the endpoint, multiplied by the
cube of the length parameter.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

def cubicFree (x : ℝ) := phaseVar x*(1+2*Density.geom x)
def cubicTile (p : ℕ) (x : ℝ) := cubicFree x-(p:ℝ)^3*radialThird (Density.geom (x^p))

theorem cubic_center (p : ℕ) (x : ℝ) :
    (1+Density.geom x)*(3*(Density.variance p x+(1+Density.mean p x)^2)-
      3*(1+Density.mean p x)+1)-(p:ℝ)^3*Density.geom (x^p)-
      3*(1+Density.mean p x)*Density.variance p x-(1+Density.mean p x)^3 = cubicTile p x := by
  unfold cubicTile cubicFree radialThird phaseVar Density.variance Density.mean
  ring

theorem cubic_sum (hp : 0 < p) (hx : 0 < x) (hu : x < 1) :
    (∑ j ∈ range p, phaseLength p x j^3*x^(j+1)) = cubicTile p x*Density.words p x := by
  have he (j : ℕ) : phaseLength p x j^3*x^(j+1) =
      ((j:ℝ)+1)^3*x^(j+1)-3*(1+Density.mean p x)*(((j:ℝ)+1)^2*x^(j+1))+
      3*(1+Density.mean p x)^2*(((j:ℝ)+1)*x^(j+1))-(1+Density.mean p x)^3*x^(j+1) := by
    unfold phaseLength
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,cubic_raw hp hx hu,
    phase_second hp hx hu,phase_first hp hx hu,phase_sum hx hu]
  rw [← cubic_center]
  ring

end Patterns.Weighted.AxisFlow
