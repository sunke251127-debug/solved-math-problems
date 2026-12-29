import Patterns.AxisFlowShortUnit

/-!
# One free increment per single tile

At width three the third choice can be discarded in
a lower bound. The two remaining choices reproduce
Pascal's recursion, including at zero excess.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R : ℝ}

theorem walk_three (s n r a : ℕ) :
    Space.walk 3 s n (r+1) a =
      Space.walk 3 s n r (a+1)+Space.walk 3 s n r (a+2)+Space.walk 3 s n r (a+3) := by
  rw [Space.walk,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,zero_add] <;> rfl

theorem shifted_complement (h : n=a+s+j) :
    shifted n s a = ((s+j).choose j:ℝ) := by
  rw [shifted,if_pos (by omega : a ≤ n),show n-a=s+j by omega,
    ← Nat.choose_symm (show s ≤ s+j by omega),Nat.add_sub_cancel_left]

theorem walk_increments (h : n=a+s+r+j) :
    ((s+r).choose j:ℝ) ≤ Space.walk 3 s n r a := by
  induction r generalizing a j with
  | zero =>
    rw [Space.walk,Nat.add_zero,shifted_complement (show n=a+s+j by omega)]
    exact Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
  | succ r ih =>
    rw [walk_three]
    apply le_trans _ (le_add_of_nonneg_right (Space.walk_nn _ _ _ _ _))
    cases j with
    | zero =>
      rw [Nat.choose_zero_right]
      have hl := ih (a:=a+1) (j:=0) (by omega)
      rw [Nat.choose_zero_right] at hl
      exact hl.trans (le_add_of_nonneg_right (Space.walk_nn _ _ _ _ _))
    | succ j =>
      rw [← Nat.add_assoc s r 1,Nat.choose_succ_succ,Nat.cast_add,add_comm ((s+r).choose j:ℝ)]
      exact add_le_add (ih (a:=a+1) (j:=j+1) (by omega)) (ih (a:=a+2) (j:=j) (by omega))

end Patterns.Weighted.AxisFlow
