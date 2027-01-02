import Patterns.AxisFlowPhaseGeometric
import Patterns.AxisFlowPhaseSingle

/-!
# The centered renewal equation

The two alternatives are one ordinary tile with one
free step, or one dimer with two free steps. Their
weighted sum has zero drift and an explicit variance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R : ℝ}
  {X Y U V A B D W G Z : ℂ}

def phaseOne (p : ℕ) (x e t : ℝ) :=
  phaseDrift (phaseGeo x t*phaseShort p x t) t ((e-1)*saddleLoss p x)

def phaseTwo (p : ℕ) (x e t : ℝ) :=
  phaseDrift (phaseGeo x t*phaseGeo x t) t (2*e*saddleLoss p x)

def phaseLinear (p : ℕ) (x e t : ℝ) :=
  (↑(1-waveRatio e):ℂ)*phaseOne p x e t

def phaseConstant (p : ℕ) (x e t : ℝ) :=
  (waveRatio e:ℂ)*phaseTwo p x e t

theorem phase_drift_zero (he : 0 < e) (u : ℝ) :
    (1-waveRatio e)*((e-1)*u)+waveRatio e*(2*e*u) = 0 := by
  rw [waveRatio]
  field_simp
  ring

theorem phase_variance (he : 0 < e) (p : ℕ) (x : ℝ) :
    (1-waveRatio e)*(phaseVar x+Density.variance p x+((e-1)*saddleLoss p x)^2)+
      waveRatio e*(phaseVar x+phaseVar x+(2*e*saddleLoss p x)^2) =
        (1+waveRatio e)*Density.spread p x e := by
  rw [saddle_spread]
  unfold fixedSpread phaseVar waveRatio
  field_simp
  ring

theorem phase_linear_le (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (he : 0 < e) (hf : e < 1) (t : ℝ) :
    ‖phaseLinear p x e t‖ ≤ 1-waveRatio e := by
  have hw := (sub_pos.mpr (wave_ratio_range he hf).2).le
  rw [phaseLinear,norm_mul,Complex.norm_of_nonneg hw]
  exact mul_le_of_le_one_right hw (((phase_geo_control hx hu t).mul
    (phase_short_control hp hx hu t)).drift _).1

theorem phase_constant_le (hx : 0 < x) (hu : x < 1)
    (he : 0 < e) (hf : e < 1) (p : ℕ) (t : ℝ) :
    ‖phaseConstant p x e t‖ ≤ waveRatio e := by
  have hw := (wave_ratio_range he hf).1.le
  have hg := phase_geo_control hx hu t
  rw [phaseConstant,norm_mul,Complex.norm_of_nonneg hw]
  exact mul_le_of_le_one_right hw ((hg.mul hg).drift _).1

theorem phase_centered (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (he : 0 < e) (hf : e < 1) (t : ℝ) :
    ‖phaseLinear p x e t+phaseConstant p x e t-1‖ ≤
      (1+waveRatio e)*(t^2*Density.spread p x e)/2 := by
  obtain ⟨hb,hb'⟩ := wave_ratio_range he hf
  have hg := phase_geo_control hx hu t
  have hs := phase_short_control hp hx hu t
  have hh := phase_weighted (sub_pos.mpr hb').le hb.le (by ring)
    (phase_drift_zero he (saddleLoss p x))
    ((hg.mul hs).drift ((e-1)*saddleLoss p x)).2 ((hg.mul hg).drift (2*e*saddleLoss p x)).2
  rw [phase_variance he] at hh
  refine hh.trans_eq ?_
  ring

end Patterns.Weighted.AxisFlow
