import Patterns.AxisFlowDilationRow

/-!
# The exact derivative identity with a boundary

For the shorter term of a marked row the number of
ordinary positions is smaller by one. Its count must
therefore be restored explicitly in the difference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

theorem lengthDiff_eq (p n s r a : ℕ) (z : ℝ) :
    lengthDiff p n s r a z = markDiff p n s r a z := by
  induction r using Nat.twoStepInduction generalizing a with
  | zero =>
    simp only [lengthDiff,main,dilate_base,markDiff,marked,mul_zero,sub_zero]
  | one =>
    have hh := dilate_walk p n s 0 a (shifted n s)
    simp only [dilate_base,sum_const_zero] at hh
    simp only [lengthDiff,markDiff,main,marked,mul_zero,sum_const_zero,add_zero,zero_add,
      sub_zero,show a+1+p=a+p+1 by omega]
    exact hh
  | more r ih ih' =>
    rw [lengthDiff_step,markDiff_step]
    simp only [ih,ih']

theorem dilate_mix (e : ℝ) (p n s r a : ℕ) (z : ℝ) :
    dilation n s r a (mix main e p n s r a z) (mix main e p n s r (a+1) z) +
        front main e p n s r a z =
      ((p:ℝ)-2)*z*mix marked e p n s r a z - p*z*mix marked e p n s r (a+1) z -
        p*mix marked e p n s (r+1) (a+1) z := by
  cases r with
  | zero =>
    simp [mix,front,marked,main,dilate_base]
  | succ r =>
    have hh := lengthDiff_eq p n s (r+1) a z
    have ht := lengthDiff_eq p n s r a z
    simp only [mix_succ,front,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    unfold lengthDiff markDiff dilation at hh ht
    unfold dilation
    rw [Nat.cast_succ] at hh ⊢
    linarith only [hh,congrArg (fun x : ℝ => e*x) ht]

end Patterns.Weighted.AxisFlow
