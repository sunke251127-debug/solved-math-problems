import Patterns.AxisFlowTripleWalk

/-!
# Lower coefficient at each fixed number of dimers

Retain the term using the optional initial edge when
the edge is present. This removes at most one slot.
The remaining excess is spent on independent increments.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R : ℝ}

theorem triple_core_lower (hi : 2*i ≤ r) (hn : n=a+s+r+i+l) :
    ((r-i).choose i:ℝ)*((s+(r-2*i)).choose l:ℝ) ≤ core 3 s n r i a := by
  rw [core]
  exact mul_le_mul_of_nonneg_left (walk_increments (by omega)) (by positivity)

theorem triple_term_lower (hb : b ≤ 1) (hi : 2*i < r) (hn : n=s+r+i+l) :
    ((r-1-i).choose i:ℝ)*((s+r-1-2*i).choose l:ℝ) ≤ term 3 b s n r i b := by
  obtain _|r := r
  · omega
  rw [term]
  interval_cases b
  · rw [Nat.cast_zero,zero_mul,add_zero]
    apply le_trans _ (triple_core_lower (s:=s) (l:=l) (i:=i)
      (r:=r+1) (a:=0) (by omega) (by omega : n=0+s+(r+1)+i+l))
    exact mul_le_mul (Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega)))
      (Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))) (by positivity) (by positivity)
  rw [Nat.cast_one,one_mul]
  apply le_trans _ (le_add_of_nonneg_left (core_nn _ _ _ _ _ _))
  rw [show r+1-1-i=r-i by omega,show s+(r+1)-1-2*i=s+(r-2*i) by omega]
  exact triple_core_lower (by omega) (by omega)

end Patterns.Weighted.AxisFlow
