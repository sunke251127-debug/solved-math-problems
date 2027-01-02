import Patterns.AxisFlowEllipseComplex
import Patterns.AxisFlowPhaseCoefficients

/-!
# Turning the two-slot phase into a positive constant

Center the ordinary step at half the width.
The dimer then has no phase. This operation
does not change the root modulus.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ}

def ellipseTurn (p : ℕ) (t : ℝ) := phaseUnit (-((p:ℝ)/2)*t)

def ellipseStep (p : ℕ) (x t : ℝ) :=
  arcStep p (arcPoint x t)/(Density.words p x:ℂ)*ellipseTurn p t

def ellipseRoot (p : ℕ) (x z t : ℝ) (A : ℂ) :=
  A/(Density.root p z x:ℂ)*ellipseTurn p t

theorem ellipse_turn (p : ℕ) (x t : ℝ) :
    arcPoint x t^p*ellipseTurn p t^2 = (x:ℂ)^p := by
  rw [phase_arc_power,Complex.ofReal_pow,ellipseTurn,sq,mul_assoc,phase_shift,
    phase_shift,show (p:ℝ)+(-((p:ℝ)/2)+ -((p:ℝ)/2)) = 0 by ring]
  simp [phaseUnit]

theorem ellipse_mono (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (t : ℝ) :
    arcStep p (arcPoint x t)*ellipseTurn p t/(Density.root p z x:ℂ) =
      ↑(1-waveRatio (Density.share p x z))*ellipseStep p x t := by
  have hs : (Density.words p x:ℂ) =
      (↑(1-waveRatio (Density.share p x z)):ℂ)*(Density.root p z x:ℂ) :=
    by exact_mod_cast (phase_masses hp hx hu hz).1
  have hw := Complex.ofReal_ne_zero.mpr (Density.words_pos hp hx hu).ne'
  have hr := Complex.ofReal_ne_zero.mpr (wave_root_pos hp hx hu hz).ne'
  rw [ellipseStep]
  field_simp
  rw [hs]
  ring

theorem ellipse_dimer (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (t : ℝ) :
    (z:ℂ)*arcPoint x t^p*ellipseTurn p t^2/(Density.root p z x:ℂ)^2 =
      (waveRatio (Density.share p x z):ℂ) := by
  have hr := Complex.ofReal_ne_zero.mpr (wave_root_pos hp hx hu hz).ne'
  rw [mul_assoc,ellipse_turn,div_eq_iff (pow_ne_zero _ hr)]
  exact_mod_cast (phase_masses hp hx hu hz).2

theorem ellipse_quadratic (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (hh : A^2=arcStep p (arcPoint x t)*A+z*arcPoint x t^p) :
    ellipseRoot p x z t A^2 =
      ↑(1-waveRatio (Density.share p x z))*ellipseStep p x t*ellipseRoot p x z t A+
        waveRatio (Density.share p x z) := by
  rw [← ellipse_mono hp hx hu hz,← ellipse_dimer hp hx hu hz t,ellipseRoot,mul_pow,
    div_pow,hh]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

end Patterns.Weighted.AxisFlow
