import Patterns.AxisFlowPhaseMixture

/-!
# Undoing the two individual centerings

The same speed removes the mean per slot from both
types of tiles. A dimer uses two copies of the phase.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R : ℝ}
  {X Y U V A B D W G Z : ℂ}

def phaseStep (p : ℕ) (x e t : ℝ) :=
  phaseFree x t * phaseUnit (-Density.slope p x e*t)

def phaseScale (p : ℕ) (x z t : ℝ) :=
  phaseStep p x (Density.share p x z) t/(Density.root p z x:ℂ)

theorem phase_one_eq (p : ℕ) (x e t : ℝ) :
    phaseOne p x e t =
      arcStep p (arcPoint x t)/(Density.words p x:ℂ)*phaseStep p x e t := by
  have hh : -(1+Density.geom x)+ -(1+Density.mean p x)+(e-1)*saddleLoss p x =
      -Density.slope p x e := by
    unfold saddleLoss Density.slope
    ring
  rw [phaseOne,phaseDrift,phaseGeo,phaseShort,phaseStep,← hh]
  rw [← phase_shift,← phase_shift]
  ring

theorem phase_two_eq (p : ℕ) (x e t : ℝ) :
    phaseTwo p x e t =
      phaseUnit ((p:ℝ)*t)*phaseStep p x e t^2 := by
  have hh : -(1+Density.geom x)+ -(1+Density.geom x)+2*e*saddleLoss p x =
      (p:ℝ)+ -Density.slope p x e+ -Density.slope p x e := by
    rw [saddle_speed]
    ring
  rw [phaseTwo,phaseDrift,phaseGeo,phaseStep]
  have ht := congrArg (fun a : ℝ => phaseUnit (a*t)) hh
  change phaseUnit ((-(1+Density.geom x)+ -(1+Density.geom x)+2*e*saddleLoss p x)*t) =
    phaseUnit (((p:ℝ)+ -Density.slope p x e+ -Density.slope p x e)*t) at ht
  simp only [← phase_shift] at ht
  linear_combination (phaseFree x t)^2*ht

theorem phase_step_norm (hx : 0 < x) (hu : x < 1) (p : ℕ) (e t : ℝ) :
    ‖phaseStep p x e t‖ = waveCut x t := by
  rw [phaseStep,norm_mul,phase_norm_one,mul_one,phase_free_norm hx hu]

theorem phase_scale_norm (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (t : ℝ) :
    ‖phaseScale p x z t‖ = waveCut x t / Density.root p z x := by
  rw [phaseScale,norm_div,phase_step_norm hx hu,
    Complex.norm_of_nonneg (wave_root_pos hp hx hu hz).le]

theorem phase_scale_ne (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (t : ℝ) :
    phaseScale p x z t ≠ 0 := by
  apply norm_pos_iff.mp
  rw [phase_scale_norm hp hx hu hz]
  exact div_pos (wave_decay hu (arc_norm hx.le t)).1 (wave_root_pos hp hx hu hz)

end Patterns.Weighted.AxisFlow
