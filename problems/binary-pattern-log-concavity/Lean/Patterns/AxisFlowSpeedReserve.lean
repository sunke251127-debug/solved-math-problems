import Patterns.AxisFlowDilationBounds
import Patterns.SpaceWalk

/-!
# Strict reserve from a row without double steps

When the ordinary walk fits, its contribution makes
the bound for the forward reserve strict. This will
be applied only at the lower neighboring score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

theorem walk_paid (p n s r a : ℕ) (hz : 0 ≤ z) :
    Space.walk p s n r a ≤ main p n s r a z := by
  induction r using Nat.twoStepInduction generalizing a with
  | zero => exact le_rfl
  | one => simp [Space.walk,main]
  | more r _ ih =>
    rw [Space.walk,main]
    exact (sum_le_sum fun j _ => ih (a+j+1)).trans
      (le_add_of_nonneg_right (mul_nonneg hz (main_nn _ _ _ _ _ hz)))

theorem strict_paid (hy : 0 ≤ y) (hz : 0 ≤ z) (hp : 1 ≤ p) (hn : a+s+r ≤ n) :
    ((p:ℝ)-2)*z*mix marked y p n s r a z <
      ((n:ℝ)-a-s-r+1)*mix main y p n s r a z := by
  have ht := (Space.walk_pos hp hn).trans_le (walk_paid _ _ _ _ _ hz)
  cases r with
  | zero =>
    have hh := slack_nonneg p n s 0 a hz
    unfold slack at hh
    rw [mix_zero,mix_zero]
    linarith only [hh,ht]
  | succ r =>
    have hh := slack_nonneg p n s (r+1) a hz
    have hb := mul_nonneg hy (slack_nonneg p n s r a hz)
    simp only [mix_succ]
    unfold slack at hh hb
    rw [Nat.cast_succ] at hh ⊢
    linarith only [hh,hb,ht]

end Patterns.Weighted.AxisFlow
