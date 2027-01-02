import Patterns.AxisFlowUnarySeries

/-!
# The optional boundary dimer at width one

The first feasible dimer count goes up by one in
the longer row. The matching factor changes by the
number of singles divided by the new dimer count.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {s r j i a b n k m d l : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem unary_extra_eq (r d : ℕ) (z : ℝ) :
    unaryLead z (r+1) (d+1)*((d:ℝ)+1) = unaryLead z r d*(((r-2*d:ℕ):ℝ)*z) := by
  have hh : ((r-d).choose (d+1):ℝ)*((d:ℝ)+1) =
      ((r-d).choose d:ℝ)*((r-2*d:ℕ):ℝ) := by
    have he := Nat.choose_succ_right_eq (r-d) d
    rw [show r-d-d=r-2*d by omega] at he
    exact_mod_cast he
  rw [unaryLead,unaryLead,show r+1-(d+1)=r-d by omega,pow_succ]
  linear_combination z^d*z*hh

theorem unary_extra (hk : 1000000000000000000 ≤ k) (hr : k-2 ≤ r)
    (hd : r ≤ 2*d+6006) (hz : 0 ≤ z) (ht : z ≤ 1187800) :
    unaryLead z (r+1) (d+1) ≤ (1/10000000)*unaryLead z r d := by
  have ha : (400000000000000000:ℝ) ≤ d := by
    exact_mod_cast (show 400000000000000000 ≤ d by omega)
  have hb : ((r-2*d:ℕ):ℝ) ≤ 6006 := by
    exact_mod_cast (show r-2*d ≤ 6006 by omega)
  have hc : ((r-2*d:ℕ):ℝ)*z ≤ (1/10000000)*((d:ℝ)+1) := by
    linarith only [ha,mul_le_mul hb ht hz (by norm_num)]
  apply le_of_mul_le_mul_right _ (show 0 < (d:ℝ)+1 by positivity)
  rw [unary_extra_eq]
  have hv : 0 ≤ unaryLead z r d := by unfold unaryLead; positivity
  linarith only [mul_le_mul_of_nonneg_left hc hv]

theorem unary_series_zero (s n r m : ℕ) (z : ℝ) :
    series 1 0 s n r 0 m z = unarySum s n r 0 m z := by
  cases r <;> simp [series,term,unarySum,unaryPart]

theorem unary_series_one (s n r m : ℕ) (z : ℝ) :
    series 1 1 s n (r+1) 1 m z = unarySum s n (r+1) 1 m z+unarySum s n r 1 m z := by
  simp only [series,term,unarySum,unaryPart,Nat.cast_one,one_mul,mul_add,sum_add_distrib]

end Patterns.Weighted.AxisFlow
