import Patterns.AxisFlowStemSide

/-!
# Reality of all roots for both boundary choices

The three-term recurrence has no zero off the real axis.
At nonnegative real arguments every factor is positive.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

def factor (z : ℝ) (e : Bool) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1+C (e.toNat:ℝ)*(1+X)
  | j+2 => factor z e (j+1)+C z*(1+X)*factor z e j

theorem factor_side (hz : 0 ≤ z) {w : ℂ} (hw : w.im ≠ 0) (e : Bool) (r : ℕ) :
    0 ≤ side w (aeval w (factor z e (r+1))) (aeval w (factor z e r)) ∧
    0 < side w ((1+w)*aeval w (factor z e r)) (aeval w (factor z e (r+1))) := by
  induction r with
  | zero =>
    rw [factor,factor,map_add,map_one,map_mul,aeval_C,map_add,map_one,aeval_X]
    exact side_start hw (Nat.cast_nonneg e.toNat)
  | succ r ih =>
    rw [factor,map_add,map_mul,map_mul,aeval_C,map_add,map_one,aeval_X]
    exact side_steps hw hz ih.1 ih.2

theorem factor_roots (hz : 0 ≤ z) (e : Bool) (r : ℕ) (w : ℂ)
    (h : aeval w (factor z e r)=0) : w.im=0 := by
  by_contra hw
  have ha := (factor_side hz hw e r).2
  simp [h,side] at ha

theorem factor_pos (hz : 0 ≤ z) (e : Bool) (r : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 < eval x (factor z e r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp [factor]
    | 1 => rw [factor,eval_add,eval_one,eval_mul,eval_C,eval_add,eval_one,eval_X]; positivity
    | j+2 =>
      rw [factor,eval_add,eval_mul,eval_mul,eval_C,eval_add,eval_one,eval_X]
      exact add_pos_of_pos_of_nonneg (ih _ (by omega))
        (mul_nonneg (by positivity) (ih _ (by omega)).le)

end Stem

end Patterns.Weighted.AxisFlow
