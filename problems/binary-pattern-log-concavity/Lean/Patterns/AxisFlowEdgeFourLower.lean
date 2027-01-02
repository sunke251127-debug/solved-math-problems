import Patterns.AxisFlowEdgeMixed

/-!
# A lower coefficient for width four

Each dimer uses two excess positions. For
the ordinary tiles keep two of the four
increments and apply the binomial recursion.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {P K J p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R A B C : ℝ} {f g : Coeffs}

theorem walk_four (s n r a : ℕ) :
    Space.walk 4 s n (r+1) a =
      Space.walk 4 s n r (a+1)+Space.walk 4 s n r (a+2)+
      Space.walk 4 s n r (a+3)+Space.walk 4 s n r (a+4) := by
  rw [Space.walk,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
    sum_range_zero,zero_add] <;> rfl

theorem walk_quad (h : n=a+s+r+j) :
    ((s+r).choose j:ℝ) ≤ Space.walk 4 s n r a := by
  induction r generalizing a j with
  | zero =>
    rw [Space.walk,Nat.add_zero,shifted_complement (show n=a+s+j by omega)]
    exact Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
  | succ r ih =>
    rw [walk_four]
    apply le_trans _ (le_add_of_nonneg_right (Space.walk_nn _ _ _ _ _))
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

theorem quad_core_lower (hi : 2*i ≤ r) (hn : n=a+s+r+2*i+l) :
    ((r-i).choose i:ℝ)*((s+(r-2*i)).choose l:ℝ) ≤ core 4 s n r i a := by
  rw [core]
  exact mul_le_mul_of_nonneg_left (walk_quad (by omega)) (by positivity)

theorem quad_term_lower (hb : b ≤ 1) (hi : 2*i < r) (hn : n=s+r+2*i+l) :
    ((r-1-i).choose i:ℝ)*((s+r-1-2*i).choose l:ℝ) ≤ term 4 b s n r i b := by
  obtain _|r := r
  · omega
  rw [term]
  interval_cases b
  · rw [Nat.cast_zero,zero_mul,add_zero]
    apply le_trans _ (quad_core_lower (s:=s) (l:=l) (i:=i)
      (r:=r+1) (a:=0) (by omega) (by omega : n=0+s+(r+1)+2*i+l))
    exact mul_le_mul (Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega)))
      (Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))) (by positivity) (by positivity)
  rw [Nat.cast_one,one_mul]
  apply le_trans _ (le_add_of_nonneg_left (core_nn _ _ _ _ _ _))
  rw [show r+1-1-i=r-i by omega,show s+(r+1)-1-2*i=s+(r-2*i) by omega]
  exact quad_core_lower (by omega) (by omega)

end Patterns.Weighted.AxisFlow
