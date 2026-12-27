import Patterns.AxisFlowStairTerm

/-!
# Ordering arbitrary dimer counts as length increases

A unit of offset cancels a unit of available length.
The support criterion supplies every intermediate
coefficient needed to chain the adjacent inequalities.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Space

variable {p n a b c d i j s r q u v k h t : ℕ} {x y z w e : ℝ} {f g : ℕ → ℝ}

theorem walk_one_more (p s n q a : ℕ) :
    walk p s (n+1) q (a+1) = walk p s n q a := by
  induction q generalizing a with
  | zero => simp [walk,shifted]
  | succ q ih =>
    rw [walk,walk]
    apply sum_congr rfl
    intro i _
    rw [show a+1+i+1=a+i+1+1 by omega,ih]

theorem term_one_more (p b s n r i a : ℕ) :
    term p b s (n+1) r i (a+1) = term p b s n r i a := by
  cases r <;> simp only [term,core,show a+1+i*p=a+i*p+1 by omega,walk_one_more]

theorem term_length (hp : 24 ≤ p) (hb : b ≤ 1) (hs : 2 ≤ s)
    (hn : n+1 ≤ (s-1)*p) (r : ℕ) (h : i ≤ j) :
    term p b s (n+1) r i b*term p b s n r j b ≤
      term p b s n r i b*term p b s (n+1) r j b := by
  have ht : 2 ≤ p := by omega
  induction j,h using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ j _ ih =>
    rcases (term_nn p b s n r (j+1) b).eq_or_lt with hj|hj
    · rw [← hj,mul_zero]
      exact mul_nonneg (term_nn _ _ _ _ _ _ _) (term_nn _ _ _ _ _ _ _)
    have hw := (support ht hb).mp hj
    have hu := Nat.mul_le_mul_left (p-2) (show j ≤ j+1 by omega)
    have hpos : 0 < term p b s (n+1) r j b := term_pos ht hb (by omega) (by omega)
    have ha := term_adjacent hp hb hs hn r j b
    rw [term_one_more,term_one_more] at ha
    apply le_of_mul_le_mul_left _ hpos
    linarith only [mul_le_mul_of_nonneg_right ih (term_nn p b s (n+1) r (j+1) b),
      mul_le_mul_of_nonneg_left ha (term_nn p b s (n+1) r i b)]

end Patterns.Weighted.AxisFlow
