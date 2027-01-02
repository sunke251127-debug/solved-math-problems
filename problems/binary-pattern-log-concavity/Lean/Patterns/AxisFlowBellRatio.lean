import Patterns.AxisFlowBellHeight

/-!
# The first-root coefficient near zero

Estimate the difference in the numerator and
the difference in the root gap before dividing.
The boundary factor is allowed to exceed one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_ratio (hR : 0 < R) (hv : 1 ≤ v) (hq : 0 ≤ q) (hl : q ≤ 1)
    (hx : 0 ≤ x) (he : q*y=R) (hb : R*v=R+(n:ℝ))
    (hd : R/2 ≤ ‖D‖) (ha : ‖A-(R:ℂ)‖ ≤ x*R) (hg : ‖D-(y:ℂ)‖ ≤ x*R) :
    ‖(A+n)/(D*(v:ℂ))-(q:ℂ)‖ ≤ 4*x := by
  have hp := zero_lt_one.trans_le hv
  have ht := (half_pos hR).trans_le hd
  have hn := mul_ne_zero (norm_pos_iff.mp ht) (Complex.ofReal_ne_zero.mpr hp.ne')
  have hw : (q:ℂ)*y*v=(R:ℂ)+n := by
    exact_mod_cast (show q*y*v=R+(n:ℝ) by rw [he,hb])
  have hm : A+n-(q:ℂ)*(D*(v:ℂ)) = (A-R)-(q:ℂ)*(D-y)*v := by
    linear_combination -hw
  rw [div_sub' hn,mul_comm (D*(v:ℂ)) (q:ℂ),hm,norm_div,norm_mul D,Complex.norm_of_nonneg hp.le,
    div_le_iff₀ (mul_pos ht hp)]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg hp.le,Complex.norm_of_nonneg hq]
  have hh := (mul_le_of_le_one_left (norm_nonneg (D-y)) hl).trans hg
  linarith only [ha,mul_le_mul_of_nonneg_right hh hp.le,
    le_mul_of_one_le_right (mul_nonneg hx hR.le) hv,
    mul_le_mul_of_nonneg_right hd (mul_nonneg hx hp.le)]

end Patterns.Weighted.AxisFlow
