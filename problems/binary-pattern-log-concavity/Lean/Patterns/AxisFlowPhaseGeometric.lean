import Patterns.AxisFlowPhaseControl
import Patterns.AxisFlowWaveAngle

/-!
# The geometric factor after subtracting its mean

Multiply through by the geometric denominator.
The numerator becomes a two-point characteristic
function with zero mean.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R : ℝ}
  {X Y U V A B D W G Z : ℂ}

def phaseFree (x t : ℝ) := waveG (arcPoint x t)/(Density.geom x:ℂ)

def phaseGeo (x t : ℝ) := phaseFree x t*phaseUnit (-(1+Density.geom x)*t)

def phaseVar (x : ℝ) := Density.geom x*(1+Density.geom x)

theorem phase_free_den (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    phaseFree x t*(1-arcPoint x t) = (1-(x:ℂ))*phaseUnit t := by
  have hn := norm_pos_iff.mp ((sub_pos.mpr hu).trans_le (wave_dist (arc_norm hx.le t)))
  have h₁ : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h₂ : (1:ℂ)-x ≠ 0 := by exact_mod_cast (sub_pos.mpr hu).ne'
  rw [phaseFree,waveG,div_mul_eq_mul_div,div_mul_cancel₀ _ hn]
  rw [Density.geom,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one]
  change (x:ℂ)*phaseUnit t/((x:ℂ)/(1-x)) = _
  field_simp <;> ring

theorem phase_free_norm (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    ‖phaseFree x t‖ = waveCut x t := by
  have hn := (sub_pos.mpr hu).trans_le (wave_dist (arc_norm hx.le t))
  rw [waveCut,waveDecay,eq_div_iff hn.ne',← norm_mul,phase_free_den hx hu,norm_mul,
    phase_norm_one,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_pos.mpr hu).le]

theorem phase_geo_den (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    (phaseGeo x t-1)*(1-arcPoint x t) =
      (↑(1-x):ℂ)*phaseUnit (-Density.geom x*t)+x*phaseUnit (1*t)-1 := by
  rw [phaseGeo,sub_mul,mul_right_comm,phase_free_den hx hu,one_mul,mul_assoc,
    ← phase_join,show t+ -(1+Density.geom x)*t = -Density.geom x*t by ring,
    Complex.ofReal_sub,Complex.ofReal_one,one_mul]
  change (1-(x:ℂ))*phaseUnit (-Density.geom x*t)-(1-x*phaseUnit t) = _
  ring

theorem phase_geo_control (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    PhaseControl (phaseGeo x t) t (phaseVar x) := by
  have hg : (1-x)*Density.geom x = x := by
    rw [Density.geom,mul_div_cancel₀ _ (sub_pos.mpr hu).ne']
  have hh := phase_weighted (sub_pos.mpr hu).le hx.le (by ring)
    (show (1-x)*(-Density.geom x)+x*1=0 by linarith only [hg])
    (w:=(-Density.geom x)^2) (q:=1^2) (t:=t)
    (X:=phaseUnit (-Density.geom x*t)) (Y:=phaseUnit (1*t))
    (by rw [← mul_pow, mul_comm t]; exact phase_quad _)
    (by rw [← mul_pow, mul_comm t]; exact phase_quad _)
  rw [← phase_geo_den hx hu,norm_mul] at hh
  constructor
  · rw [phaseGeo,norm_mul,phase_norm_one,mul_one,phase_free_norm hx hu]
    exact (wave_decay hu (arc_norm hx.le t)).2
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hu)
  refine (mul_le_mul_of_nonneg_left (wave_dist (arc_norm hx.le t)) (norm_nonneg _)).trans
    (hh.trans_eq ?_)
  unfold phaseVar
  linarith only [congrArg (fun a => t^2*a) hg]

end Patterns.Weighted.AxisFlow
