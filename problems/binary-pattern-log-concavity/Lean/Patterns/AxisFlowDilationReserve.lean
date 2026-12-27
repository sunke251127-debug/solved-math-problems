import Patterns.AxisFlowDilationRow

/-!
# Free letters left after paying for the marked steps

An ordinary step uses at least one letter. The
remaining cost of a double step is p minus two.
The bound is valid even for a zero row.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

def slack (p n s r a : ℕ) (z : ℝ) :=
  ((n:ℝ)-a-s-r)*main p n s r a z - ((p:ℝ)-2)*z*marked p n s r a z

theorem extra_step (p n s r a : ℕ) (z : ℝ) :
    ((n:ℝ)-a-s-((r:ℝ)+1))*(∑ j ∈ range p, main p n s r (a+j+1) z) -
      ((p:ℝ)-2)*z*(∑ j ∈ range p, marked p n s r (a+j+1) z) =
    ∑ j ∈ range p, (slack p n s r (a+j+1) z + j*main p n s r (a+j+1) z) := by
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold slack
  push_cast
  ring

theorem slack_empty (p n s a : ℕ) (hz : 0 ≤ z) :
    0 ≤ slack p n s 0 a z := by
  rw [slack,main,marked,mul_zero,sub_zero,Nat.cast_zero,sub_zero]
  by_cases h : a+s ≤ n
  · have he : (a:ℝ)+s ≤ n := by exact_mod_cast h
    exact mul_nonneg (by linarith only [he]) (main_nn p n s 0 a hz)
  by_cases ha : a ≤ n
  · rw [shifted,if_pos ha,Nat.choose_eq_zero_of_lt (by omega : n-a < s),Nat.cast_zero,mul_zero]
  rw [shifted,if_neg ha,mul_zero]

theorem slack_nonneg (p n s r a : ℕ) (hz : 0 ≤ z) :
    0 ≤ slack p n s r a z := by
  induction r using Nat.twoStepInduction generalizing a with
  | zero =>
    exact slack_empty _ _ _ _ hz
  | one =>
    have ht := extra_step p n s 0 a z
    simp only [main,marked,sum_const_zero,mul_zero,sub_zero,Nat.cast_zero,zero_add] at ht
    rw [slack,main,marked,Nat.cast_one,mul_zero,sub_zero,ht]
    exact sum_nonneg fun j _ => add_nonneg (slack_empty _ _ _ _ hz)
      (mul_nonneg (Nat.cast_nonneg _) (main_nn p n s 0 (a+j+1) hz))
  | more r ih ih' =>
    have ht := extra_step p n s (r+1) a z
    have he := sum_nonneg (s:=range p) fun j _ =>
      add_nonneg (ih' (a+j+1)) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) j)
        (main_nn p n s (r+1) (a+j+1) hz))
    rw [← ht] at he
    have hh := mul_nonneg hz (ih (a+p))
    rw [slack] at hh ⊢
    rw [main,marked]
    push_cast at he hh ⊢
    linarith only [he,hh]

end Patterns.Weighted.AxisFlow
