import Patterns.AxisFlowRow

/-!
# The length difference for one ordinary step

Weight the two consecutive counts by the numbers
of remaining letters. The interior shifts cancel in
pairs and leave one term at the far endpoint.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

def dilation (n s r a : ℕ) (u v : ℝ) :=
  ((n:ℝ)-a-s-r)*u-((n:ℝ)-a)*v

theorem dilate_base (n s a : ℕ) :
    dilation n s 0 a (shifted n s a) (shifted n s (a+1)) = 0 := by
  by_cases h : a+1 ≤ n
  · let j := n-(a+1)
    have hj : n-a=j+1 := by dsimp [j]; omega
    rw [dilation,shifted,if_pos (by omega : a ≤ n),shifted,if_pos h,hj,Nat.cast_zero,sub_zero]
    have he : (n:ℝ)-a=↑(j+1:ℕ) := by
      rw [← Nat.cast_sub (by omega : a ≤ n),hj]
    rw [he]
    rcases le_or_gt s (j+1) with hs|hs
    · have hh : (j.choose s:ℝ)*↑(j+1:ℕ) = ((j+1).choose s:ℝ)*↑(j+1-s:ℕ) := by
        exact_mod_cast Nat.choose_mul_succ_eq j s
      rw [Nat.cast_sub hs] at hh
      change (↑(j+1:ℕ)-(s:ℝ))*↑((j+1).choose s)-↑(j+1:ℕ)*(j.choose s:ℝ) = 0
      linarith only [hh]
    rw [Nat.choose_eq_zero_of_lt hs,Nat.choose_eq_zero_of_lt (by omega : n-(a+1) < s)]
    simp
  rcases lt_or_eq_of_le (by omega : n ≤ a) with h|h
  · simp [dilation,shifted,h.not_ge,show ¬a+1 ≤ n by omega]
  subst n
  cases s <;> simp [dilation,shifted]

theorem dilate_walk (p n s r a : ℕ) (f : ℕ → ℝ) :
    dilation n s (r+1) a (∑ j ∈ range p, f (a+j+1)) (∑ j ∈ range p, f (a+1+j+1)) =
      (∑ j ∈ range p, dilation n s r (a+j+1) (f (a+j+1)) (f (a+j+1+1))) -
      (p:ℝ)*f (a+p+1) := by
  let g := fun j : ℕ => (j:ℝ)*f (a+j+1)
  have he : (∑ j ∈ range p, (g j-g (j+1))) = -((p:ℝ)*f (a+p+1)) := by
    rw [sum_range_sub']
    simp [g]
  rw [sub_eq_add_neg _ ((p:ℝ)*f (a+p+1)),← he]
  unfold dilation
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  dsimp only [g]
  rw [show a+1+j+1=a+j+1+1 by omega,show a+(j+1)+1=a+j+1+1 by omega]
  push_cast
  ring

end Patterns.Weighted.AxisFlow
