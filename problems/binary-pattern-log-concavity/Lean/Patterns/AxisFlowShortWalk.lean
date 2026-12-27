import Patterns.SpaceWalk

/-!
# Two bounds from one telescoping identity

Removing the upper limit on the size of each single
gives an ordinary binomial. The lower bound subtracts
the cost of one oversized single at each possible position.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Space Finset

variable {p s n r d a b i j t k l m : ℕ} {x y q z E L U : ℝ}

theorem single_upper (p s n r a : ℕ) :
    walk p s n r a ≤ shifted n (s+r) a := by
  induction r generalizing a with
  | zero => exact le_rfl
  | succ r ih =>
    rw [walk]
    apply le_trans (sum_le_sum (s:=range p) fun i _ => ih (a+i+1))
    rw [telescope,← Nat.add_assoc]
    exact sub_le_self _ (LongPattern.shift_nonnegative _ _ _)

theorem capped_walk_lower (p s n r a : ℕ) :
    shifted n (s+r) a - (r:ℝ)*shifted n (s+r) (a+p) ≤ walk p s n r a := by
  induction r generalizing a with
  | zero => simp [walk]
  | succ r ih =>
    have he (i : ℕ) : a+i+1+p = a+p+i+1 := by omega
    rw [walk]
    apply le_trans _ (sum_le_sum (s:=range p) fun i _ => ih (a+i+1))
    simp only [he,sum_sub_distrib,← mul_sum,telescope,Nat.cast_succ,← Nat.add_assoc s r 1]
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r)
      (LongPattern.shift_nonnegative n (s+r+1) (a+p+p))]

theorem edge_pascal (n a d : ℕ) (hd : 1 ≤ d) :
    shifted n d (1+a) + shifted n (d-1) (1+a) = shifted n d a := by
  have he := pascal n (d-1) a
  rw [show d-1+1=d by omega] at he
  rw [Nat.add_comm 1 a]
  linarith only [he]

end Patterns.Weighted.AxisFlow
