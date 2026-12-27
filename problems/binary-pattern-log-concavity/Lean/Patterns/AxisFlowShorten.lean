import Patterns.AxisFlowSingles
import Patterns.AxisFlowSlots

/-!
# Shortening a distinguished double tile

One mark raises the score by one and adds a positive
multiple of p to the length. Subtracting the next possible
shift leaves precisely the one-block contribution.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

private theorem mark_step (p n s j a : ℕ) (z : ℝ) :
    marked p n s (j+2) a z =
    (∑ i ∈ range p, marked p n s (j+1) (a+i+1) z) +
      (main p n s j (a+p) z + z * marked p n s j (a+p) z) := by
  rw [marked]

theorem shorten (p n s r a : ℕ) (z : ℝ) :
    marked p n (s+1) (r+1) a z - marked p n (s+1) (r+1) (a+p) z =
      singles p n s r (a+p) z := by
  induction r using Nat.twoStepInduction generalizing a with
  | zero => simp [singles_zero,marked]
  | one =>
    rw [singles_one,mark_step,mark_step]
    simp only [marked,sum_const_zero,zero_add,mul_zero,add_zero]
    rw [shift_sum]
    rfl
  | more j ih ih' =>
    have hh :
        (∑ i ∈ range p, marked p n (s+1) (j+2) (a+i+1) z) -
        (∑ i ∈ range p, marked p n (s+1) (j+2) (a+p+i+1) z) =
        ∑ i ∈ range p, singles p n s (j+1) (a+p+i+1) z := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [show a+p+i+1=a+i+1+p by omega]
      exact ih' _
    rw [show j+2+1=j+1+2 by omega,mark_step p n (s+1) (j+1) a,
      mark_step p n (s+1) (j+1) (a+p),singles_step,sum_add_distrib,← shift_sum]
    linarith only [hh,congrArg (fun t : ℝ => z*t) (ih (a+p))]

end Patterns.Weighted.AxisFlow
