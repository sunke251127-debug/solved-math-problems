import Patterns.AxisBandSide
import Patterns.AxisBandSwitch

/-!
# Derivative tests on both sides of a switch

The reference is the minimum of two smooth branches. At
a tie both inequalities apply, without taking a derivative
of that minimum.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Joint LocalAxis Low

variable {P K J j : ℕ} {t : ℝ} {c : Center}

theorem flat_fall (a t : ℝ) : fall (fun _ => a) t = 0 := by
  rw [fall,(hasDerivAt_const t a).deriv,neg_zero,zero_mul]

theorem odd_fall (hp : 1 ≤ P) (ht : 0 < t) (ho : j%2 = 1) :
    fall (oddBranch P j) t = drop P j t := by
  rw [fall,(branch_deriv hp ht ho).deriv,neg_div,neg_neg,div_mul_cancel₀ _ ht.ne']

theorem Edge.left_flat (h : Edge P K J .left t c) (ht : 0 < t)
    (he : scale 1 K ≤ oddBranch P (firstOddAtLeast K) t) : fall c.gap t ≤ 0 := by
  have hh := h.upper ht (hasDerivAt_const t (scale 1 K)).differentiableAt
    (min_eq_left he) (fun _ => min_le_left _ _)
  rwa [flat_fall] at hh

theorem Edge.right_flat (h : Edge P K J .right t c) (ht : 0 < t)
    (he : scale 1 K ≤ oddBranch P (firstOddAtLeast K) t) : 0 ≤ fall c.gap t := by
  have hh := h.lower ht (hasDerivAt_const t (scale 1 K)).differentiableAt
    (min_eq_left he) (fun _ => min_le_left _ _)
  rwa [flat_fall] at hh

theorem Edge.left_odd (h : Edge P K J .left t c) (hp : 1 ≤ P) (ht : 0 < t)
    (he : oddBranch P (firstOddAtLeast K) t ≤ scale 1 K) :
    fall c.gap t ≤ drop P (firstOddAtLeast K) t := by
  have hh := h.upper ht (branch_deriv hp ht (firstOddAtLeast_odd K)).differentiableAt
    (min_eq_right he) (fun _ => min_le_right _ _)
  rwa [odd_fall hp ht (firstOddAtLeast_odd K)] at hh

theorem Edge.right_odd (h : Edge P K J .right t c) (hp : 1 ≤ P) (ht : 0 < t)
    (he : oddBranch P (firstOddAtLeast K) t ≤ scale 1 K) :
    drop P (firstOddAtLeast K) t ≤ fall c.gap t := by
  have hh := h.lower ht (branch_deriv hp ht (firstOddAtLeast_odd K)).differentiableAt
    (min_eq_right he) (fun _ => min_le_right _ _)
  rwa [odd_fall hp ht (firstOddAtLeast_odd K)] at hh

theorem Edge.left_bound (h : Edge P K J .left t c) (hp : 1 ≤ P) (ht : 0 < t) :
    fall c.gap t ≤ drop P (firstOddAtLeast K) t := by
  rcases le_total (oddBranch P (firstOddAtLeast K) t) (scale 1 K) with he|he
  · exact h.left_odd hp ht he
  exact (h.left_flat ht he).trans (drop_pos hp ht _).le

theorem Edge.right_bound (h : Edge P K J .right t c) (hp : 1 ≤ P) (ht : 0 < t) :
    0 ≤ fall c.gap t := by
  rcases le_total (oddBranch P (firstOddAtLeast K) t) (scale 1 K) with he|he
  · exact (drop_pos hp ht _).le.trans (h.right_odd hp ht he)
  exact h.right_flat ht he

theorem Edge.right_high (h : Edge P K J .right t c) (hp : 1 ≤ P) (ht : 0 < t)
    (he : 1/4 ≤ drop P (firstOddAtLeast K) t) : 1/4 ≤ fall c.gap t :=
  he.trans (h.right_odd hp ht (active hp ht he).le)

end Patterns.Weighted.AxisBand
