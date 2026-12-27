import Patterns.AxisFlowSpeedStep

/-!
# Accumulating the length cost in every orientation

Each ordinary or double step preserves the budget.
Allow half a width for the leading edge and use
monotonicity for the remaining difference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

theorem budget_line (p n r a : ℕ) (hs : 2 ≤ s) (hz : 0 ≤ z) :
    0 ≤ budgetAt p n s r a (main p n s r a z) (main p n s r (a+1) z) := by
  have hs' : 1 ≤ s := by omega
  induction r using Nat.twoStepInduction generalizing a with
  | zero => exact budget_base p n a hs'
  | one =>
    have ht := budget_walk p n 0 a hs hz (fun b => budget_base _ _ b hs')
    simpa only [main] using ht
  | more r ih ih' =>
    have ht := budget_walk p n (r+1) a hs hz ih'
    have hh := mul_nonneg hz (budget_pair p n s r a (ih (a+p))
      (main_decreases p n r (a+p) hs' hz))
    rw [main,main,show a+1+p=a+p+1 by omega]
    unfold budgetAt at ht hh ⊢
    linarith only [ht,hh]

theorem budget_mix (p n r a : ℕ) (hs : 2 ≤ s) (hz : 0 ≤ z) (hy : 0 ≤ y) :
    0 ≤ budgetAt p n s r a (mix main y p n s r a z) (mix main y p n s r (a+1) z) +
      (p:ℝ)/2 * mix main y p n s r a z := by
  have ht := add_nonneg (budget_line p n r a hs hz)
    (mul_nonneg (show 0 ≤ (p:ℝ)/2 by positivity) (main_nn p n s r a hz))
  cases r with
  | zero => simpa only [mix_zero] using ht
  | succ r =>
    have hd := sub_nonneg.mpr (main_decreases p n r a (by omega : 1 ≤ s) hz)
    have hh := mul_nonneg hy (budget_line p n r a hs hz)
    have he := mul_nonneg hy (mul_nonneg (sq_nonneg (p:ℝ)) hd)
    simp only [mix_succ]
    unfold budgetAt at ht hh ⊢
    rw [Nat.cast_succ] at ht ⊢
    linarith only [ht,hh,he]

end Patterns.Weighted.AxisFlow
