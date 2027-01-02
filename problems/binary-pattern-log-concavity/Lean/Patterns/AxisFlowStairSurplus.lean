import Patterns.AxisFlowStairStack

/-!
# Ordering two different boundary weights

The extra boundary contribution has just one more
ordinary step than the comparison row. The full sum
handles the unmarked term. The two-step estimate
handles the boundary term.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Space

variable {p n a b c d i j s r q u v k h t : ℕ} {x y z w e : ℝ} {f g : ℕ → ℝ}

theorem stack_surplus (hp : 24 ≤ p) (hs : 2 ≤ s) (hn : n ≤ (s-1)*p)
    (he : 0 ≤ e) (q a : ℕ) :
    walk p s n (q+1) a*stack p s n e q (a+p+1) ≤
      walk p s n (q+1) (a+1)*stack p s n e q (a+p) := by
  have hh := (fast_walk hs hn q).row.toStair.roll_right (le_refl (a+p))
  cases q with
  | zero => exact hh
  | succ q =>
    have he' := mul_le_mul_of_nonneg_right ((fast_walk hs hn q).pair hp a) he
    rw [stack,withEdge,withEdge]
    change roll p (roll p (walk p s n q)) a *
        (e*walk p s n q (a+p+1)+roll p (walk p s n q) (a+p+1)) ≤
      roll p (roll p (walk p s n q)) (a+1) *
        (e*walk p s n q (a+p)+roll p (walk p s n q) (a+p))
    change roll p (roll p (walk p s n q)) a*roll p (walk p s n q) (a+p+1) ≤
      roll p (roll p (walk p s n q)) (a+1)*roll p (walk p s n q) (a+p) at hh
    linarith only [hh,he']

theorem stack_order (hp : 24 ≤ p) (hs : 2 ≤ s) (hn : n ≤ (s-1)*p)
    (he : 0 ≤ e) (hu : e ≤ 1) (hx : e ≤ x) (h : q = 0 → e = 0) (a : ℕ) :
    stack p s n x (q+2) a*stack p s n e q (a+p+1) ≤
      stack p s n x (q+2) (a+1)*stack p s n e q (a+p) := by
  rw [stack_pair_eq _ _ _ _ _ q a h,stack_pair_eq _ _ _ _ _ q (a+1) h]
  linarith only [(fast_stack hs hn he hu q).pair hp a,
    mul_le_mul_of_nonneg_left (stack_surplus hp hs hn he q a) (sub_nonneg.mpr hx)]

end Patterns.Weighted.AxisFlow
