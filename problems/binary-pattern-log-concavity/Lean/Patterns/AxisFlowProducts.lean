import Patterns.AxisFlowAffine

/-!
# Clearing the middle count by two adjacent binomial identities

All products involving binomial coefficients remain in the
natural numbers. Only the last statements compare values of
the gap or its slope as real numbers.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Recovery

variable {T b k L p q d : ℕ}

theorem left_ratio (ht : 2 ≤ T) (b : ℕ) :
    ways (T-2) (b+2)*((b+1)*(b+2)) = T*(T-1)*ways T b := by
  have he := right_shift (T-2) (b:=b+2) (by omega)
  rw [show T-2+1=T-1 by omega,show T-2+2=T by omega,
    show b+2-2=b by omega,show b+2-1=b+1 by omega] at he
  rw [Nat.mul_comm (ways _ _),Nat.mul_comm (b+1),← he,Nat.mul_comm (T-1)]

theorem ratio (ht : 2 ≤ T) (hb : 2 ≤ b) :
    ways (T-2) (b+2)*ways (T+2) (b-2)*((T+1)*(T+2)*((b+1)*(b+2))) =
      T*(T-1)*(b*(b-1))*ways T b^2 := by
  calc
    _ = (ways (T-2) (b+2)*((b+1)*(b+2)))*((T+1)*(T+2)*ways (T+2) (b-2)) := by ring
    _ = _ := by rw [left_ratio ht,right_shift T hb]; ring

theorem clear_cost (hb : 2 ≤ b)
    (h : cost k L p b*q < d*Recovery.mass T b) :
    (k+1)*L*ways (T+2) (b-2)*((k+3)*p^2)*q < d*ways T b^2 := by
  apply cancel_right (d:=(T+1)*(T+2))
  calc
    _ = (k+1)*L*((k+3)*p^2)*q*((T+1)*(T+2)*ways (T+2) (b-2)) := by ring
    _ = cost k L p b*q*ways T b := by rw [right_shift T hb]; unfold cost; ring
    _ < d*Recovery.mass T b*ways T b := Nat.mul_lt_mul_of_pos_right h (ways_pos T b)
    _ = _ := by unfold Recovery.mass; ring

theorem real_ratio (ht : 2 ≤ T) (hb : 2 ≤ b) :
    (ways (T-2) (b+2):ℝ)*ways (T+2) (b-2)/(ways T b:ℝ)^2 =
      (T:ℝ)*((T:ℝ)-1)*((b:ℝ)*((b:ℝ)-1))/
        (((T:ℝ)+1)*((T:ℝ)+2)*(((b:ℝ)+1)*((b:ℝ)+2))) := by
  have hh := congrArg (fun n : ℕ => (n:ℝ)) (ratio ht hb)
  push_cast [Nat.cast_sub (by omega : 1 ≤ T),Nat.cast_sub (by omega : 1 ≤ b)] at hh
  have he : 0 < (ways T b:ℝ) := by exact_mod_cast ways_pos T b
  exact (div_eq_div_iff (by positivity) (by positivity)).mpr hh

end Patterns.Weighted.AxisFlow
