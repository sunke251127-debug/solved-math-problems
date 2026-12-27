import Patterns.ContactDegree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Exact derivatives of the literal word moments

Only words ending in one enter the sum. Overlapping occurrences
have their original multiplicities. The order-zero moment is the
original row, even with an empty support or at zero activity.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Joint
open TwoRun (occurrences)

variable {z : ℝ}

def extra (c : Center) (w : List Bool) :=
  occurrences (block c.start (c.a+1) (c.b+1)) (w ++ [true])

def baseHits (c : Center) (w : List Bool) :=
  occurrences [c.base,!c.base] (w ++ [true])

def raw (c : Center) (i r : ℕ) (z : ℝ) :=
  sumWords (c.n-1) fun w => (extra c w : ℝ)^r *
    mark z i (baseHits c w) (extra c w)

theorem raw_zero (c : Center) (i : ℕ) (z : ℝ) : raw c i 0 z = c.row z i := by
  unfold raw Center.row
  have := c.hn
  cases he : c.n with
  | zero => omega
  | succ n =>
    simp only [pow_zero,one_mul,count,Nat.add_sub_cancel,extra,baseHits]

private theorem sum_deriv (n : ℕ) (z : ℝ) (f : List Bool → ℝ → ℝ) (g : List Bool → ℝ)
    (h : ∀ w, HasDerivAt (f w) (g w / z) z) :
    HasDerivAt (fun x => sumWords n (fun w => f w x)) (sumWords n g / z) z := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    refine ih (fun w x => f (false::w) x + f (true::w) x)
      (fun w => g (false::w) + g (true::w)) ?_
    intro w
    rw [add_div]
    exact (h (false::w)).add (h (true::w))

private theorem term_deriv (hz : 0 < z) (i r a b : ℕ) :
    HasDerivAt (fun x => (b:ℝ)^r * mark x i a b)
      ((b:ℝ)^(r+1) * mark z i a b / z) z := by
  by_cases h : a+b = i
  · simp only [mark,if_pos h]
    by_cases hb : b = 0
    · subst b
      simpa using (hasDerivAt_const z ((0:ℝ)^r))
    have he : (b:ℝ)^(r+1) * z^b / z = (b:ℝ)^r * (b * z^(b-1)) := by
      rw [pow_succ,div_eq_iff hz.ne',show z^b=z^(b-1)*z by
        rw [← pow_succ,show b-1+1=b by omega]]
      ring
    rw [he]
    exact (hasDerivAt_pow b z).const_mul _
  simpa only [mark,if_neg h,mul_zero,zero_div] using (hasDerivAt_const z (0:ℝ))

theorem raw_deriv (c : Center) (i r : ℕ) (hz : 0 < z) :
    HasDerivAt (raw c i r) (raw c i (r+1) z / z) z := by
  exact sum_deriv (c.n-1) z (fun w x => (extra c w:ℝ)^r *
    mark x i (baseHits c w) (extra c w))
    (fun w => (extra c w:ℝ)^(r+1) * mark z i (baseHits c w) (extra c w))
    (fun _ => term_deriv hz i r _ _)

theorem row_deriv (c : Center) (i : ℕ) (hz : 0 < z) :
    HasDerivAt (fun x => c.row x i) (raw c i 1 z / z) z := by
  have he : raw c i 0 = fun x => c.row x i := funext (raw_zero c i)
  rw [← he]
  exact raw_deriv c i 0 hz

end Patterns.Weighted.AxisBand
