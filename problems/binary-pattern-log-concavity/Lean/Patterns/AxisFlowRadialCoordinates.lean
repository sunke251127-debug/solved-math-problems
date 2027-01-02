import Patterns.AxisFlowThinProfile

/-!
# Removing the length scale from the saddle estimates

Use a = 1 / (p (1-x)), b = 1/p and q = geom (x^p).
The length speed and the loss are measured in units
of p. Variances are measured in units of p².
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k r : ℕ} {c : Center} {x z a b q d e m v f s g w y u t : ℝ}

def radialFree (a b : ℝ) := a*(a-b)
def radialTile (a b q : ℝ) := radialFree a b-q*(1+q)
def radialFixed (a b q e : ℝ) := radialFree a b+e*radialTile a b q
def radialMix (e : ℝ) := e*(1-e^2)
def radialVar (a b q d e : ℝ) := radialFixed a b q e+radialMix e*d^2
def radialSpeed (a d e : ℝ) := a+1/2-e*d
def radialLoss (p : ℕ) (x : ℝ) := saddleLoss p x/(p:ℝ)

theorem radial_width (hp : 0 < p) (x : ℝ) :
    (p:ℝ)*width p x = 1+Density.geom x := by
  rw [width,mul_div_cancel₀ _ (by positivity)]

theorem radial_loss (hp : 0 < p) (x : ℝ) :
    radialLoss p x = 1/2-width p x+Density.geom (x^p) := by
  unfold radialLoss saddleLoss Density.cost width Density.mean
  field_simp <;> ring

theorem radial_free (hp : 0 < p) (x : ℝ) :
    phaseVar x = (p:ℝ)^2*radialFree (width p x) (1/(p:ℝ)) := by
  unfold phaseVar radialFree width
  field_simp <;> ring

theorem radial_tile (hp : 0 < p) (x : ℝ) :
    Density.variance p x =
      (p:ℝ)^2*radialTile (width p x) (1/(p:ℝ)) (Density.geom (x^p)) := by
  rw [radialTile,mul_sub,← radial_free hp]
  unfold Density.variance phaseVar
  ring

theorem radial_fixed (hp : 0 < p) (x e : ℝ) :
    fixedSpread p x e =
      (p:ℝ)^2*radialFixed (width p x) (1/(p:ℝ)) (Density.geom (x^p)) e := by
  change phaseVar x+e*Density.variance p x = _
  rw [radial_free hp,radial_tile hp,radialFixed]
  ring

end Patterns.Weighted.AxisFlow
