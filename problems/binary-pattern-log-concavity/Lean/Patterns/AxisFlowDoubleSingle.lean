import Patterns.AxisFlowRow
import Patterns.AxisFlowTripleWalk
import Patterns.SwitchLaw

/-!
# A free monomer at width two

The lower estimate keeps only monomers of length one.
For the upper estimate Pascal telescoping removes the
upper bound on their lengths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem double_shift_free (n s a : ℕ) : shifted n s (a+1) ≤ shifted n (s+1) a := by
  rw [pascal]
  exact sub_le_self _ (LongPattern.shift_nonnegative _ _ _)

theorem double_two_shift (n s a : ℕ) : shifted n s (a+2) ≤ shifted n (s+2) a :=
  (double_shift_free n s (a+1)).trans (double_shift_free n (s+1) a)

theorem double_single (hz : 0 ≤ z) (n s r a : ℕ)
    (h : ∀ b, pol z r*shifted n s (b+r) ≤ main 2 n s r b z ∧
      main 2 n s r b z ≤ pol z r*shifted n (s+r) b) :
    pol z r*shifted n s (a+(r+1)) ≤ (∑ i ∈ range 2, main 2 n s r (a+i+1) z) ∧
    (∑ i ∈ range 2, main 2 n s r (a+i+1) z) ≤ pol z r*shifted n (s+(r+1)) a := by
  constructor
  · rw [show a+(r+1)=a+0+1+r by omega]
    exact (h _).1.trans (single_le_sum (f:=fun i => main 2 n s r (a+i+1) z)
      (fun i _ => main_nn _ _ _ _ _ hz) (mem_range.mpr (by decide : 0 < 2)))
  apply (sum_le_sum (s:=range 2) fun i _ => (h (a+i+1)).2).trans
  rw [← mul_sum,telescope,← Nat.add_assoc]
  exact mul_le_mul_of_nonneg_left
    (sub_le_self _ (LongPattern.shift_nonnegative _ _ _)) (pol_pos hz _).le

end Patterns.Weighted.AxisFlow
