import Patterns.AxisFlowBroadBudget

/-!
# A second order bound for differences of powers

Take out the linear term before bounding the norm.
The recurrence leaves one product of differences,
which gives the exact triangular factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

def broadRemainder (A B : ℂ) (n : ℕ) :=
  A^(n+2)-B^(n+2)-((n:ℂ)+2)*(A-B)*B^(n+1)

theorem broad_recurrence (A B : ℂ) (n : ℕ) :
    broadRemainder A B (n+1) =
      broadRemainder A B n*B+(A^(n+2)-B^(n+2))*(A-B) := by
  unfold broadRemainder
  push_cast
  ring

theorem broad_taylor (hx : 0 ≤ x) (ha : ‖A‖ ≤ x) (hb : ‖B‖ ≤ x)
    (hv : ‖A-B‖ ≤ v) (n : ℕ) :
    ‖broadRemainder A B n‖ ≤ ((n:ℝ)+2)*((n:ℝ)+1)/2*v^2*x^n := by
  have hp := (norm_nonneg _).trans hv
  induction n with
  | zero =>
    have he : broadRemainder A B 0 = (A-B)^2 := by
      simp only [broadRemainder,Nat.cast_zero,zero_add,pow_one]
      ring
    rw [he,norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq (by push_cast; ring)
  | succ n ih =>
    have ht := bell_telescope hx ha hb hv (n+1)
    rw [broad_recurrence]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Nat.cast_succ]
    apply (add_le_add (mul_le_mul ih hb (norm_nonneg _) (by positivity))
      (mul_le_mul ht hv (norm_nonneg _) (by positivity))).trans_eq
    push_cast
    ring

end Patterns.Weighted.AxisFlow
