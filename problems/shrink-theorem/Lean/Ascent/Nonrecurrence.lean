import Ascent.Asymptotic
import Ascent.Factorial
import Ascent.GrowthPeaks
import Ascent.NonP
import Ascent.Differential

namespace Ascent

open Polynomial

/-- No nonzero tuple of real polynomials gives a recurrence, even after
    dropping an arbitrary finite set of initial equations. -/
theorem no_recurrence {d : Nat} (P : Fin d → ℝ[X]) (nz : ∃ i, P i ≠ 0) (start : Nat) :
    ¬ ∀ n ≥ start, ∑ i, (P i).eval (n:ℝ) * (A (n+i):ℝ) = 0 :=
  NonP.no_polynomial_recurrence (a := fun n => (A n:ℝ)) (fun n => Nat.cast_nonneg (A n))
    (Growth.egf_large_peaks A 35 33 A_pos A_le_factorial sharp_log_eventually) P nz start

/-- The ordinary generating series admits no nonzero homogeneous linear
    differential equation with real polynomial coefficients. -/
theorem ogf_not_dfinite {d : Nat} (P : Fin d → ℝ[X]) (nz : ∃ i, P i ≠ 0) :
    Differential.ordinaryOperator P (PowerSeries.mk (fun n => (A n:ℝ))) ≠ 0 :=
  Differential.no_ordinary_equation _ (fun _ h start => no_recurrence _ h start) P nz

end Ascent
