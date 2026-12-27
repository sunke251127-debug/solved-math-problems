import Patterns.AxisBandOdd
import Patterns.Cutoff

/-!
# A uniform bound at the switch of the minimum

When the constant term is active the odd branch has logarithmic
drop strictly below one quarter. Equality with the threshold
therefore forces the odd branch to be strictly active.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Low

variable {P K : ℕ} {z : ℝ}

theorem price (K : ℕ) :
    let i := firstOddAtLeast K
    (i:ℝ) * (scale 1 i - scale 1 K) < 1/4 := by
  dsimp only
  have h : firstOddAtLeast K = K ∨ firstOddAtLeast K = K+1 := by
    unfold firstOddAtLeast
    split <;> simp
  rcases h with h|h
  · rw [h,sub_self,mul_zero]
    norm_num
  rw [h,scale,scale,Nat.cast_add,Nat.cast_one]
  field_simp
  nlinarith [show 0 ≤ (K:ℝ) by positivity,sq_nonneg (K:ℝ)]

theorem switch_bound (hp : 1 ≤ P) (hz : 0 < z)
    (h : scale 1 K ≤ oddBranch P (firstOddAtLeast K) z) :
    drop P (firstOddAtLeast K) z < 1/4 := by
  have hl := (drop_bounds hp hz (firstOddAtLeast_odd K)).2
  exact hl.trans_lt ((mul_le_mul_of_nonneg_left (sub_le_sub_left h (scale 1 (firstOddAtLeast K)))
    (Nat.cast_nonneg (α:=ℝ) (firstOddAtLeast K))).trans_lt (price K))

theorem active (hp : 1 ≤ P) (hz : 0 < z)
    (h : 1/4 ≤ drop P (firstOddAtLeast K) z) :
    oddBranch P (firstOddAtLeast K) z < scale 1 K :=
  lt_of_not_ge fun he => h.not_gt (switch_bound hp hz he)

end Patterns.Weighted.AxisBand
