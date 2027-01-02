import Patterns.AxisFlowStairPace
import Patterns.SpaceWalk

/-!
# Simultaneous ratio bounds for a walk and its first difference

Pascal's identity lowers the order by one. Both rows
can therefore be treated by the same moving sums,
including the optional boundary.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n a b c d i j s r q u v k h t : ℕ} {x y z w e : ℝ} {f g : ℕ → ℝ}

def dropOne (f : ℕ → ℝ) (a : ℕ) := f a - f (a+1)

structure Fast (p : ℕ) (f : ℕ → ℝ) : Prop where
  row : Paced p f
  grad : Paced p (dropOne f)

theorem fast_binomial (hs : 2 ≤ s) (hn : n ≤ (s-1)*p) : Fast p (shifted n s) := by
  cases s with
  | zero => omega
  | succ s =>
    rw [Nat.succ_sub_one] at hn
    have he : dropOne (shifted n (s+1)) = fun a => shifted n s (a+1) := by
      funext a
      exact (Space.pascal n s a).symm
    refine ⟨paced_binomial (by omega) (hn.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))),?_⟩
    rw [he]
    exact (paced_binomial (by omega) hn).shift

theorem dropOne_roll (p : ℕ) (f : ℕ → ℝ) : dropOne (roll p f) = roll p (dropOne f) := by
  funext a
  simp only [dropOne,roll]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [show a+1+j+1=a+j+1+1 by omega]

theorem Fast.full (hf : Fast p f) : Fast p (roll p f) := by
  refine ⟨hf.row.full,?_⟩
  rw [dropOne_roll]
  exact hf.grad.full

theorem Fast.border (hf : Fast p f) (he : 0 ≤ e) (hu : e ≤ 1) :
    Fast p (withEdge p e f) := by
  refine ⟨hf.row.border he hu,?_⟩
  have ht : dropOne (withEdge p e f) = withEdge p e (dropOne f) := by
    funext a
    have hh := congrFun (dropOne_roll p f) a
    simp only [withEdge,dropOne]
    simp only [dropOne] at hh
    linarith only [hh]
  rw [ht]
  exact hf.grad.border he hu

theorem fast_walk (hs : 2 ≤ s) (hn : n ≤ (s-1)*p) (q : ℕ) :
    Fast p (Space.walk p s n q) := by
  induction q with
  | zero => exact fast_binomial hs hn
  | succ _ ih => exact ih.full

end Patterns.Weighted.AxisFlow
