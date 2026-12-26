import Patterns.SecondKernel
import Mathlib.Tactic.Ring

/-!
# Evaluating the moment registers over the reals

Casting after the computation in natural numbers gives exactly
the pair obtained by running the same additions and products
in the reals. No rational division occurs in the registers.
-/

noncomputable section
namespace Patterns.Weighted.Second.Bounds

def real (x : Moments ℕ) : Moments ℝ := ⟨x.m,x.c,x.e⟩

private theorem advance_cast (P d N : ℕ) (x y : Moments ℕ) :
    real (advance P d N x y) = advance (P:ℝ) d N (real x) (real y) := by
  simp [real,advance,initial]

theorem run_cast (P d N n : ℕ) :
    (real (run P d N n).1,real (run P d N n).2) = run (P:ℝ) d N n := by
  induction n with
  | zero => simp [run,real,initial]
  | succ n ih =>
    simp only [run,← ih,advance_cast]

private theorem plus_cast (k : ℕ) (x : Moments ℕ) :
    ((plus k x : ℕ) : ℝ) = plus k (real x) := by
  simp [plus,real]

private theorem minus_cast (k : ℕ) (x : Moments ℕ) :
    ((minus k x : ℕ) : ℝ) = minus k (real x) := by
  simp [minus,real]

theorem totals_cast (P d N n : ℕ) :
    ((totals P d N n).1 : ℝ) = (totals (P:ℝ) d N n).1 ∧
    ((totals P d N n).2 : ℝ) = (totals (P:ℝ) d N n).2 := by
  simp only [totals,← run_cast,← advance_cast,positive,negative,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,plus_cast,minus_cast]
  exact ⟨rfl,rfl⟩

end Patterns.Weighted.Second.Bounds
