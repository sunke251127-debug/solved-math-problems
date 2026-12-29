import Patterns.AxisFlowBellDamping

/-!
# From a single step to the whole power

Bound the difference of the full powers. For
the count remove one step afterwards, paying
only the centered displacement of that step.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def bellWeight (u : ℝ) := Real.exp (-(u^2/3))
def bellModel (u : ℝ) := Real.exp (-(u^2/2))

theorem bell_weight (u : ℝ) : 0 < bellModel u ∧ bellModel u ≤ bellWeight u := by
  refine ⟨Real.exp_pos _,Real.exp_le_exp.mpr ?_⟩
  linarith only [sq_nonneg u]

theorem bell_power_bound (hr : 6 ≤ r) (hv : 0 ≤ v) (he : (r:ℝ)*v = u^2) :
    Real.exp (-(2/5)*v)^(r-1) ≤ bellWeight u := by
  rw [← Real.exp_nat_mul,bellWeight,Real.exp_le_exp,Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_one]
  have hl : (6:ℝ) ≤ r := by exact_mod_cast hr
  linarith only [he,mul_le_mul_of_nonneg_right hl hv]

theorem bell_total_power (hr : 6 ≤ r) (hx : 0 ≤ x) (hl : x ≤ 1/100)
    (hv : 0 ≤ v) (he : (r:ℝ)*v = u^2) (hh : v ≤ 3*x^2)
    (ha : ‖A-1+↑(v/2:ℝ)‖ ≤ 8*x*v) :
    ‖A‖^(r-1) ≤ bellWeight u ∧
      ‖A^r-(bellModel u:ℂ)‖ ≤ 9*x*u^2*bellWeight u := by
  obtain ⟨hn,hb,hd⟩ := bell_damp hx hl hv hh ha
  have hf := bell_power_bound hr hv he
  refine ⟨(pow_le_pow_left₀ (norm_nonneg _) hn _).trans hf,?_⟩
  have ht := bell_telescope (Real.exp_pos _).le hn hb hd (r-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r),← Nat.cast_add_one,
    Nat.sub_add_cancel (by omega : 1 ≤ r),← Complex.ofReal_pow,← Real.exp_nat_mul,
    show (r:ℝ)* -(v/2) = -(u^2/2) by linarith only [he]] at ht
  apply ht.trans
  rw [show (r:ℝ)*(9*x*v) = 9*x*u^2 by rw [← he]; ring]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

theorem bell_power (hr : 6 ≤ r) (hx : 0 ≤ x) (hl : x ≤ 1/100)
    (hv : 0 ≤ v) (he : (r:ℝ)*v = u^2) (hh : v ≤ 3*x^2)
    (ha : ‖A-1+↑(v/2:ℝ)‖ ≤ 8*x*v) (hc : ‖A-1‖ ≤ 2/3*v) :
    ‖A^(r-1)-(bellModel u:ℂ)‖ ≤ (9*u^2+1)*x*bellWeight u := by
  obtain ⟨hm,ht⟩ := bell_total_power hr hx hl hv he hh ha
  have hg : ‖1-A‖ ≤ x := by
    rw [norm_sub_rev]
    linarith only [hc,hh,hx,mul_le_mul_of_nonneg_right hl hx]
  have hd := norm_add_le (A^(r-1)*(1-A)) (A^r-(bellModel u:ℂ))
  rw [show A^(r-1)*(1-A)+(A^r-(bellModel u:ℂ)) = A^(r-1)-(bellModel u:ℂ) by
        rw [mul_sub,mul_one,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
        ring,
      norm_mul,norm_pow] at hd
  have hw := (bell_weight u).1.trans_le (bell_weight u).2
  linarith only [hd,ht,mul_le_mul hm hg (norm_nonneg _) hw.le]

end Patterns.Weighted.AxisFlow
