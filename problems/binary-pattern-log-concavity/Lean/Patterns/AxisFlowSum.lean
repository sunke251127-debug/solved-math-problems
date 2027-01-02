import Patterns.AxisFlowDifference

/-!
# A positive sum indexed by shorter lengths

The first length is the representative of n modulo p in
the interval from 1 to p. In particular no summand uses an
empty word. All shorter lengths are positive, also in the
case of a length divisible by p.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Finset

variable {l : ℕ} {c : Center} {z : ℝ}

def initial (c : Center) := (c.n-1) % c.p + 1

def steps (c : Center) := (c.n-1) / c.p

def lengthAt (c : Center) (l : ℕ) := initial c + c.p*l

theorem first (c : Center) : 1 ≤ initial c ∧ initial c ≤ c.p := by
  have ht := Nat.mod_lt (c.n-1) (show 0 < c.p from c.hp)
  unfold initial
  omega

theorem finish (c : Center) : lengthAt c (steps c) = c.n := by
  have := Nat.mod_add_div (c.n-1) c.p
  have := c.hn
  unfold lengthAt initial steps
  omega

theorem shorter (h : l < steps c) :
    1 ≤ lengthAt c l ∧ lengthAt c l + c.p ≤ c.n := by
  have ht := Nat.mul_le_mul_left c.p (show l+1 ≤ steps c from h)
  rw [Nat.mul_succ] at ht
  have hh := finish c
  have hl := (first c).1
  unfold lengthAt at hh ⊢
  omega

theorem telescope (c : Center) (i l : ℕ) (z : ℝ) :
    atLength marked c (lengthAt c l) (i+1) z =
      ∑ a ∈ range l, atLength singles c (lengthAt c a) i z := by
  induction l with
  | zero =>
    rw [lengthAt,mul_zero,add_zero,start c (first c).2,sum_range_zero]
  | succ l ih =>
    rw [sum_range_succ,← ih,show lengthAt c (l+1) = lengthAt c l + c.p by
      rw [lengthAt,lengthAt,Nat.mul_succ,Nat.add_assoc]]
    linarith only [difference c (lengthAt c l) i z]

def total (c : Center) (i : ℕ) (z : ℝ) :=
  ∑ a ∈ range (steps c), atLength singles c (lengthAt c a) i z

theorem total_eq (c : Center) (i : ℕ) (hz : 0 < z) :
    total c i z = AxisBand.raw c (i+1) 1 z / z := by
  rw [total,← telescope,finish,derivative_eq c _ hz]

theorem total_nn (c : Center) (i : ℕ) (hz : 0 ≤ z) : 0 ≤ total c i z :=
  sum_nonneg fun _ _ => nonneg _ _ _ hz

end Patterns.Weighted.AxisFlow
