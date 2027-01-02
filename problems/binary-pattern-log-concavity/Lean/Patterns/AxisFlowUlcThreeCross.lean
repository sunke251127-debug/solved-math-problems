import Patterns.AxisFlowUlcThreeBase

/-!
# The mixed term for four free coordinates

The correction convolved with the ramp is nondecreasing. Thus
whenever the first ratio is at least one third, the mixed term
is bounded by the square of the once-translated coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem three_twice (d t : ℕ) :
    (hitSquare d ⊛ hitSquare d ⊛ threePile) (d+(d+t)) =
      ((d:ℝ)+2)^4 * prior (prior threePile) t +
      2*((d:ℝ)+2)^2 * prior (hitWedge d ⊛ hitRamp) (d+t) +
      (hitWedge d ⊛ hitWedge d) (d+(d+t)) := by
  rw [three_split,hit_distrib,lag_right,Length.swap (hitSquare d) (hitWedge d),
    wedge_product,hit_distrib,lag_right]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,lag_one]
  rw [three_prior]
  ring

theorem three_mixed (d t : ℕ) :
    (hitSquare d ⊛ hitSquare d ⊛ threePile) (d+(d+t)) * threePile t -
      (hitSquare d ⊛ threePile) (d+t)^2 ≤
    2*((d:ℝ)+2)^2 * (prior (hitWedge d ⊛ hitRamp) (d+t) * threePile t -
      (hitWedge d ⊛ hitRamp) (d+t) * prior threePile t) := by
  rw [three_twice,three_at]
  linarith only [wedge_bare d t,mul_le_mul_of_nonneg_left (three_base.adj_prior t)
    (show (0:ℝ) ≤ ((d:ℝ)+2)^4 by positivity)]

theorem wedge_ramp_mono (d n : ℕ) :
    prior (hitWedge d ⊛ hitRamp) n ≤ (hitWedge d ⊛ hitRamp) n := by
  rw [← prior_right,convolve,convolve]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (wedge_nn d i)
  cases n-i with
  | zero => rw [prior,ramp_eval]; positivity
  | succ j => rw [prior,ramp_eval,ramp_eval,Nat.cast_succ]; linarith

theorem wedge_ramp_nn (d n : ℕ) : 0 ≤ (hitWedge d ⊛ hitRamp) n :=
  convolve_nn (wedge_nn d) (boxes_nn 1 1 0) n

end Patterns.Weighted.AxisFlow
