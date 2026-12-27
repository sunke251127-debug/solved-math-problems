import Mathlib.Data.Nat.Choose.Bounds
import Patterns.AxisFlowShortWalk
import Patterns.SpaceLimit

/-!
# A common envelope for both orientations

The optional first step and the original offset cancel
by Pascal's rule. The term with a fully tiled row is
included even though the shorter row then vanishes.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Space Finset

variable {p s n r d a b i j t k l m : ℕ} {x y q z E L U : ℝ}

theorem core_upper (hr : r ≤ m) (p s n i a : ℕ) :
    core p s n r i a ≤ (m:ℝ)^i * shifted n (s+(r-2*i)) (a+i*p) := by
  rw [core]
  have hm : ((r-i).choose i : ℝ) ≤ (m:ℝ)^i := by
    exact_mod_cast (Nat.choose_le_choose i (show r-i ≤ m by omega)).trans (Nat.choose_le_pow m i)
  exact mul_le_mul hm (single_upper _ _ _ _ _) (walk_nn _ _ _ _ _) (by positivity)

theorem term_upper (hb : b ≤ 1) (hr : 1 ≤ r) (hm : r ≤ m) (hs : 1 ≤ s)
    (p n i : ℕ) :
    term p b s n r i b ≤ (m:ℝ)^i * shifted n (s+r-2*i) (i*p) := by
  rcases le_or_gt (2*i) r with hi|hi
  · obtain _|r := r
    · omega
    rw [term,show s+(r+1)-2*i=s+(r+1-2*i) by omega]
    interval_cases b
    · rw [Nat.cast_zero,zero_mul,add_zero]
      simpa only [Nat.zero_add] using core_upper hm p s n i 0
    rw [Nat.cast_one,one_mul,← edge_pascal n (i*p) (s+(r+1-2*i)) (by omega),mul_add]
    apply add_le_add (core_upper hm _ _ _ _ _)
    rcases le_or_gt (2*i) r with h|h
    · rw [show s+(r+1-2*i)-1=s+(r-2*i) by omega]
      exact core_upper (by omega) _ _ _ _ _
    rw [over h]
    exact mul_nonneg (by positivity) (LongPattern.shift_nonnegative _ _ _)
  rw [term_over hi]
  exact mul_nonneg (by positivity) (LongPattern.shift_nonnegative _ _ _)

end Patterns.Weighted.AxisFlow
