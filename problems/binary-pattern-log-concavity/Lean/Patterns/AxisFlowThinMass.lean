import Patterns.AxisFlowThinCentral

/-!
# Normalizing by the exact truncated Gaussian mass

Both readings are compared to the same positive
quantity. No numerical evaluation of the Gaussian
integral or its normalization is used.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def thinMass (e : ℝ) := bellHeight e*(∫ u in (0:ℝ)..10, bellModel u)

theorem thin_mass_floor (he : 1/2 ≤ bellHeight e) : 5/12 ≤ thinMass e := by
  rw [thinMass]
  exact le_trans (by norm_num) (mul_le_mul he bell_model_mass
    (by norm_num) (by linarith only [he]))

theorem thin_amp_continuous (e : ℝ) : Continuous (thinAmp e) := by
  unfold thinAmp
  exact continuous_const.mul (bell_model_continuous.add (bell_major_continuous.div_const _))

theorem thin_amp_integral (he : 1/2 ≤ bellHeight e) :
    (∫ u in (0:ℝ)..10, thinAmp e u) ≤ 1004/1000*thinMass e := by
  have hm := bell_model_continuous.intervalIntegrable (μ:=volume) 0 10
  have hh : IntervalIntegrable (fun u => bellMajor u/400000) volume 0 10 :=
    (bell_major_continuous.div_const _).intervalIntegrable 0 10
  have hw : 0 ≤ bellHeight e := by linarith only [he]
  simp only [thinAmp,thinMass]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hm hh,
    intervalIntegral.integral_div]
  linarith only [mul_le_mul_of_nonneg_left bell_model_mass hw,
    mul_le_mul_of_nonneg_left bell_major_bound hw,hw]

theorem thin_error_integral (he : 1/2 ≤ bellHeight e) (hg : 0 ≤ g) (hy : 0 ≤ y) :
    (∫ u in (0:ℝ)..10, thinError g y e u) ≤
      (1+g)/400000*741+y*(1004/1000*thinMass e) := by
  have hi := (bell_major_continuous.intervalIntegrable (μ:=volume) 0 10).const_mul
    ((1+g)/400000)
  have hj := ((thin_amp_continuous e).intervalIntegrable (μ:=volume) 0 10).const_mul y
  simp only [thinError]
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left bell_major_bound (by positivity))
    (mul_le_mul_of_nonneg_left (thin_amp_integral he) hy)

end Patterns.Weighted.AxisFlow
