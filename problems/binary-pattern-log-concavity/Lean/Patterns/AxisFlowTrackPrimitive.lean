import Patterns.AxisFlowTrackTail

/-!
# An exact integral of the remaining inverse power

Evaluating the antiderivative at ten fixes the
constant. The upper endpoint contributes a term
of the favorable sign.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real ComplexConjugate

def trackRem (u : ℝ) := -(10/41)*(10/u)^41

theorem track_derivative (hu : 0 < u) :
    HasDerivAt trackRem ((10/u)^42) u := by
  have hd := (hasDerivAt_const u (10:ℝ)).div (hasDerivAt_id' u) hu.ne'
  have he := (hd.fun_pow 41).const_mul (-(10/41:ℝ))
  unfold trackRem
  convert he using 1 <;> norm_num
  rw [show (42:ℕ)=40+2 from rfl,pow_add (10/u) 40 2,div_pow (10:ℝ) u 2]
  ring

theorem track_integrable (hv : 10 ≤ v) :
    IntervalIntegrable (fun u => (10/u)^42) volume 10 v := by
  apply ContinuousOn.intervalIntegrable_of_Icc hv
  apply ContinuousOn.pow
  apply continuousOn_const.div continuousOn_id
  intro u hu
  exact ne_of_gt (lt_of_lt_of_le (by norm_num) hu.1)

theorem track_primitive (hv : 10 ≤ v) :
    (∫ u in (10:ℝ)..v, (10/u)^42) ≤ 10/41 := by
  have hd (u : ℝ) (hu : u ∈ Set.uIcc 10 v) : HasDerivAt trackRem ((10/u)^42) u := by
    rw [Set.uIcc_of_le hv] at hu
    exact track_derivative (lt_of_lt_of_le (by norm_num) hu.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (track_integrable hv)]
  have hp : 0 < v := lt_of_lt_of_le (by norm_num) hv
  have hh : trackRem v ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have he : trackRem 10= -(10/41) := by norm_num [trackRem]
  linarith only [hh,he]

theorem track_major (hv : 10 ≤ v) (hy : 0 ≤ y)
    (hf : ∀ u : ℝ, 10 ≤ u → u ≤ v → |f u| ≤ x+y*(10/u)^42) :
    |∫ u in (10:ℝ)..v, f u| ≤ (v-10)*x+y*(10/41) := by
  have ha : IntervalIntegrable (fun _ => x) volume 10 v := intervalIntegrable_const
  have hb := (track_integrable hv).const_mul y
  have he : ‖∫ u in (10:ℝ)..v, f u‖ ≤ ∫ u in (10:ℝ)..v, x+y*(10/u)^42 := by
    apply intervalIntegral.norm_integral_le_of_norm_le hv _ (ha.add hb)
    apply Eventually.of_forall
    intro u hu
    rw [Real.norm_eq_abs]
    exact hf u hu.1.le hu.2
  rw [Real.norm_eq_abs,intervalIntegral.integral_add ha hb,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (track_primitive hv) hy))

end Patterns.Weighted.AxisFlow
