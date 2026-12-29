import Patterns.AxisFlowTripleBelow

/-!
# Upper coefficient with unrestricted single tiles

Keep the exact matching factor when applying the upper
bound for a walk. If the initial edge is available, add
the two unrestricted contributions by Pascal's identity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R : ℝ}

theorem triple_core_upper (hi : 2*i ≤ r) (s n a : ℕ) :
    core 3 s n r i a ≤ ((r-i).choose i:ℝ)*shifted n (s+r-2*i) (a+i*3) := by
  rw [core,show s+r-2*i=s+(r-2*i) by omega]
  exact mul_le_mul_of_nonneg_left (single_upper _ _ _ _ _) (by positivity)

theorem triple_term_shift (hb : b ≤ 1) (hi : 2*i < r) (s n : ℕ) :
    term 3 b s n r i b ≤ ((r-i).choose i:ℝ)*shifted n (s+r-2*i) (i*3) := by
  obtain _|r := r
  · omega
  rw [term]
  interval_cases b
  · rw [Nat.cast_zero,zero_mul,add_zero]
    simpa only [Nat.zero_add] using triple_core_upper (by omega : 2*i ≤ r+1) s n 0
  rw [Nat.cast_one,one_mul,← edge_pascal n (i*3) (s+(r+1)-2*i) (by omega),
    show s+(r+1)-2*i-1=s+r-2*i by omega,mul_add]
  apply add_le_add (triple_core_upper hi.le _ _ _)
  exact (triple_core_upper (by omega : 2*i ≤ r) s n 1).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega)))
      (LongPattern.shift_nonnegative _ _ _))

theorem triple_term_upper (hb : b ≤ 1) (hi : 2*i < r) (hn : n=s+r+i+l) :
    term 3 b s n r i b ≤ ((r-i).choose i:ℝ)*((n-i*3).choose l:ℝ) := by
  apply (triple_term_shift hb hi s n).trans
  rw [shifted_complement (by omega : n=i*3+(s+r-2*i)+l),
    show s+r-2*i+l=n-i*3 by omega]

end Patterns.Weighted.AxisFlow
