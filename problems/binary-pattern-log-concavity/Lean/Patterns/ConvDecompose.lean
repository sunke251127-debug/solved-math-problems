import Mathlib.Algebra.BigOperators.Intervals
import Patterns.ConvLayer
import Patterns.ConvSlack

/-! Exact decomposition into central layers of the first input. -/

noncomputable section
namespace Patterns.Conv
open Finset

def weight (a : ℕ → ℝ) (x : ℕ → ℕ → ℝ) (i k : ℕ) : ℝ :=
  paired a i k * x i k

def reflectAt (n : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ := f (2*n-i)

theorem bracket_swap (P Q : ℕ → ℕ → ℝ) (f : ℕ → ℝ) {l d n : ℕ}
    (h : l+d = 2*n+2) :
    bracket P Q f l d = bracket Q P (reflectAt n f) l d := by
  unfold bracket
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hi' := mem_range.mp hi
  have hk' := mem_range.mp hk
  rw [show l-1-(l-1-i) = i by omega, show d-1-(d-1-k) = k by omega,
    show l-1-i+(d-1-k) = 2*n-(i+k) by omega, reflectAt, mul_comm (P _ _)]

theorem slack_swap (s t c : ℝ) (P Q : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (n : ℕ) :
    slack s t c P Q f n = slack t s c Q P (reflectAt n f) n := by
  rw [slack, slack, bracket_swap P Q f (l := n+1) (d := n+1) (n := n) (by omega),
    bracket_swap P Q f (l := n+2) (d := n) (n := n) (by omega)]
  ring

private def remPair (a : ℕ → ℝ) (x : ℕ → ℕ → ℝ) (i k : ℕ) : ℝ :=
  paired a i k * (x i k - x 0 (i+k))

private theorem bracket_split (a f : ℕ → ℝ) (x Q : ℕ → ℕ → ℝ) (l d : ℕ) :
    bracket (weight a x) Q f l d =
      bracket (paired a) Q (fun i => f i * x 0 i) l d + bracket (remPair a x) Q f l d := by
  unfold bracket
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  simp only [weight, remPair]
  ring

private theorem bracket_step (a f : ℕ → ℝ) {x : ℕ → ℕ → ℝ} (b : Balanced x)
    (Q : ℕ → ℕ → ℝ) (l d : ℕ) :
    bracket (remPair a x) Q f (l+1) (d+1) =
      bracket (weight (fun i => a (i+1)) (peel x)) Q (fun i => f (i+2)) l d := by
  unfold bracket
  rw [sum_range_succ']
  have hx (k : ℕ) : remPair a x 0 k = 0 := by simp [remPair]
  have hy (i : ℕ) : remPair a x i 0 = 0 := by simp [remPair, b.swap i 0]
  simp only [hx, zero_mul, sum_const_zero, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range_succ']
  simp only [hy, zero_mul, add_zero]
  refine sum_congr rfl fun k _ => ?_
  simp only [weight, remPair, peel, paired, Nat.add_sub_cancel, show i+1+(k+1) = i+k+2 by omega,
    show l-(i+1) = l-1-i by omega, show d-(k+1) = d-1-k by omega]

theorem slack_peel (s t c : ℝ) (a f : ℕ → ℝ) {x : ℕ → ℕ → ℝ} (b : Balanced x)
    (Q : ℕ → ℕ → ℝ) (n : ℕ) :
    slack s t c (weight a x) Q f (n+1) =
      slack s t c (paired a) Q (fun d => f d * x 0 d) (n+1) +
      slack (s+1) t c (weight (fun i => a (i+1)) (peel x)) Q (fun d => f (d+2)) n := by
  rw [slack, bracket_split, bracket_split, bracket_step a f b, bracket_step a f b, slack, slack,
    Nat.cast_add, Nat.cast_one]
  ring

theorem slack_weight_zero (s t c : ℝ) (a f : ℕ → ℝ) (x Q : ℕ → ℕ → ℝ) :
    slack s t c (weight a x) Q f 0 =
      slack s t c (paired a) Q (fun d => f d * x 0 d) 0 := by
  rw [slack_zero, slack_zero, weight]
  ring

end Patterns.Conv
