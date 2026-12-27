import Patterns.AxisFlowStairPair

/-!
# Factoring the ordinary part of a coefficient

The fractional first step may disappear when there are
no ordinary steps. With two additional steps, keep
the smaller fraction and set aside any surplus.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Space

variable {p n a b c d i j s r q u v k h t : ℕ} {x y z w e : ℝ} {f g : ℕ → ℝ}

def stack (p s n : ℕ) (e : ℝ) : ℕ → ℕ → ℝ
  | 0 => shifted n s
  | q+1 => withEdge p e (walk p s n q)

theorem fast_stack (hs : 2 ≤ s) (hn : n ≤ (s-1)*p) (he : 0 ≤ e) (hu : e ≤ 1)
    (q : ℕ) : Fast p (stack p s n e q) := by
  cases q with
  | zero => exact fast_binomial hs hn
  | succ q => exact (fast_walk hs hn q).border he hu

theorem roll_edge (p : ℕ) (e : ℝ) (f : ℕ → ℝ) :
    roll p (withEdge p e f) = withEdge p e (roll p f) := by
  funext a
  change (∑ i ∈ range p, (e*f (a+i+1)+roll p f (a+i+1))) =
    e*(∑ i ∈ range p, f (a+i+1))+(∑ i ∈ range p, roll p f (a+i+1))
  rw [sum_add_distrib,← mul_sum]

theorem stack_pair_eq (p s n : ℕ) (e x : ℝ) (q a : ℕ) (h : q = 0 → e = 0) :
    stack p s n x (q+2) a =
      roll p (roll p (stack p s n e q)) a + (x-e)*walk p s n (q+1) a := by
  cases q with
  | zero =>
    rw [h rfl,stack,stack]
    change x*walk p s n 1 a+walk p s n 2 a =
      walk p s n 2 a + (x-0)*walk p s n 1 a
    ring
  | succ q =>
    rw [stack,stack,roll_edge,roll_edge]
    change x*walk p s n (q+2) a+walk p s n (q+3) a =
      e*walk p s n (q+2) a+walk p s n (q+3) a+(x-e)*walk p s n (q+2) a
    ring

end Patterns.Weighted.AxisFlow
