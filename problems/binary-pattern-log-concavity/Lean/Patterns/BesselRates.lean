import Patterns.BesselThreshold
import Patterns.TiltInfiniteMean

/-! A quadratic successive weight ratio. The first coefficient x
sets the scale. Parameter d is in [0,1) and gives the Poisson case
at zero and order (1-d)/d-1 in the Bessel case. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

def law (x d : ℝ) : Coeffs
  | 0 => 1
  | i+1 => law x d i * (x*(1-d)) / (((i:ℝ)+1)*(1-d+i*d))

variable {x d : ℝ}

theorem law_pos (hx : 0 < x) (hd : 0 ≤ d) (hu : d < 1) (i : ℕ) : 0 < law x d i := by
  have hh := sub_pos.mpr hu
  induction i with
  | zero => exact zero_lt_one
  | succ i ih =>
    rw [law]
    positivity

theorem law_first (x : ℝ) (hu : d < 1) : law x d 1=x := by
  have hh := sub_pos.mpr hu
  rw [law,law]
  push_cast
  simp only [zero_add,zero_mul,one_mul,add_zero]
  exact mul_div_cancel_right₀ _ hh.ne'

theorem law_second (x : ℝ) (hu : d < 1) : law x d 2=x^2*(1-d)/2 := by
  rw [law,law_first _ hu]
  push_cast
  rw [one_mul,sub_add_cancel]
  ring

theorem law_third (x : ℝ) (hd : 0 ≤ d) (hu : d < 1) :
    law x d 3=x^3*(1-d)^2/(6*(1+d)) := by
  rw [law,law_second _ hu]
  push_cast
  rw [show 1-d+2*d=1+d by ring]
  field_simp
  ring

theorem law_bessel (x : ℝ) (hd : 0 < d) (hu : d < 1) :
    law x d = tip 1 (x*((1-d)/d)) (bessel ((1-d)/d)) := by
  have hh := sub_pos.mpr hu
  funext i
  induction i with
  | zero => simp [law,tip,bessel]
  | succ i ih =>
    rw [law,ih,tip,tip,bessel,pow_succ]
    field_simp

theorem law_self (hx : 0 < x) (hd : 0 < d) (hu : d < 1) :
    GlobalClosed (law x d) (law x d) ↔ d ≤ 2/5 := by
  have ha := div_pos (sub_pos.mpr hu) hd
  rw [law_bessel x hd hu,common_tilt _ _ (mul_pos hx ha),bessel_iff ha,le_div_iff₀ hd]
  constructor <;> intro h <;> linarith

end Patterns.Relative
