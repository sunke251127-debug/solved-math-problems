import Patterns.AxisFlowFocusSigned

/-!
# A third order bound with the second moment factored out

After subtracting both leading terms of the
exponential the error is bounded by the second
moment times the largest phase displacement.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def bellRem (X : ℂ) (u v : ℝ) :=
  X-1-Complex.I*(u:ℂ)+(↑(v/2:ℝ):ℂ)

theorem bell_unit (t : ℝ) :
    ‖bellRem (phaseUnit t) t (t^2)‖ ≤ |t|^3/6 := by
  have hh : ‖phaseUnit t-1-Complex.I*t-(Complex.I*t)^2/2‖ ≤ |t|^3/6 := by
    have hr := phase_rest_bound (X:=Complex.I*t) (by simp) 3
    norm_num [phaseRest,phaseUnit,norm_mul,Nat.factorial] at hr ⊢
    exact hr
  rw [show bellRem (phaseUnit t) t (t^2) =
      phaseUnit t-1-Complex.I*t-(Complex.I*t)^2/2 by
      rw [bellRem,mul_pow,Complex.I_sq]
      push_cast
      ring]
  exact hh

theorem bell_scaled (ht : |u| ≤ v) :
    ‖bellRem (phaseUnit u) u (u^2)‖ ≤ v/6*u^2 := by
  apply (bell_unit u).trans
  rw [pow_succ,sq_abs]
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg u)]

theorem bell_average (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y=1) (hz : x*u+y*v=0)
    (ha : ‖bellRem X u w‖ ≤ g*w) (hb : ‖bellRem Y v q‖ ≤ g*q) :
    ‖(x:ℂ)*X+y*Y-1+↑((x*w+y*q)/2:ℝ)‖ ≤ g*(x*w+y*q) := by
  have hh := norm_add_le ((x:ℂ)*bellRem X u w) ((y:ℂ)*bellRem Y v q)
  have he : (x:ℂ)*bellRem X u w+(y:ℂ)*bellRem Y v q =
      (x:ℂ)*X+y*Y-1+↑((x*w+y*q)/2:ℝ) := by
    have hs' : (x:ℂ)+y=1 := by exact_mod_cast hs
    have hz' : (x:ℂ)*u+y*v=0 := by exact_mod_cast hz
    unfold bellRem
    push_cast
    linear_combination -hs' - Complex.I*hz'
  rw [he,norm_mul,norm_mul,Complex.norm_of_nonneg hx,Complex.norm_of_nonneg hy] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ha hx,mul_le_mul_of_nonneg_left hb hy]

end Patterns.Weighted.AxisFlow
