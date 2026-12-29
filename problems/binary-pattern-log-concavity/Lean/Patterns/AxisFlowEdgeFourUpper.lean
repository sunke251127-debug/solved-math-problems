import Patterns.AxisFlowEdgeFourLower

/-!
# Bounding and truncating the width-four coefficients

The unrestricted walk and Pascal's identity
cover both boundary choices with the same
factorial parameters. The index stops at
half the available excess.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {P K J p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R A B C : ℝ} {f g : Coeffs}

theorem quad_core_upper (hi : 2*i ≤ r) (s n a : ℕ) :
    core 4 s n r i a ≤ ((r-i).choose i:ℝ)*shifted n (s+r-2*i) (a+i*4) := by
  rw [core,show s+r-2*i=s+(r-2*i) by omega]
  exact mul_le_mul_of_nonneg_left (single_upper _ _ _ _ _) (by positivity)

theorem quad_term_shift (hb : b ≤ 1) (hi : 2*i < r) (s n : ℕ) :
    term 4 b s n r i b ≤ ((r-i).choose i:ℝ)*shifted n (s+r-2*i) (i*4) := by
  obtain _|r := r
  · omega
  rw [term]
  interval_cases b
  · rw [Nat.cast_zero,zero_mul,add_zero]
    simpa only [Nat.zero_add] using quad_core_upper (by omega : 2*i ≤ r+1) s n 0
  rw [Nat.cast_one,one_mul,← edge_pascal n (i*4) (s+(r+1)-2*i) (by omega),
    show s+(r+1)-2*i-1=s+r-2*i by omega,mul_add]
  apply add_le_add (quad_core_upper hi.le _ _ _)
  exact (quad_core_upper (by omega : 2*i ≤ r) s n 1).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega)))
      (LongPattern.shift_nonnegative _ _ _))

theorem quad_term_upper (hb : b ≤ 1) (hi : 2*i < r) (hn : n=s+r+2*i+l) :
    term 4 b s n r i b ≤ ((r-i).choose i:ℝ)*((n-i*4).choose l:ℝ) := by
  apply (quad_term_shift hb hi s n).trans
  rw [shifted_complement (by omega : n=i*4+(s+r-2*i)+l),
    show s+r-2*i+l=n-i*4 by omega]

theorem quad_truncate (hb : b ≤ 1) (hn : n=s+r+j) (hm : j/2 ≤ m) (z : ℝ) :
    series 4 b s n r b m z =
      ∑ i ∈ range (j/2+1), z^i*term 4 b s n r i b := by
  symm
  unfold series
  apply sum_subset (range_mono (Nat.succ_le_succ hm))
  intro i _ hi
  have hl : j/2 < i := by simpa using hi
  have he : n < s+r+(4-2)*i := by omega
  rw [term_below (by decide : 2 ≤ 4) hb he,mul_zero]

end Patterns.Weighted.AxisFlow
