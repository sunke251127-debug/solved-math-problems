import Patterns.AxisFlowStemSeries

/-!
# The length kernel at width one

The length coefficients are affine past the two initial
steps. This permits the general order and defect lemmas.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial Finset Conv Length Avoid Dimer

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

theorem pair_one (hz : 0 ≤ z) : Kernel (pair 1 z) := by
  apply monotone_kernel (pair_increases 1 hz)
  · simp [pair,convolve,(step_kernel 1).zero,(domino_kernel 1).zero]
  intro n hn
  rcases le_or_gt n 2 with hu|hu
  · interval_cases n <;>
      norm_num [pair,domino_at,convolve,sum_range_succ,step_value,(step_kernel _).zero]
    all_goals nlinarith [sq_nonneg z]
  have he := pair_affine (by omega : 2*1 < n) z
  rw [show pair 1 z (n+2) = 2*pair 1 z (n+1)-pair 1 z n by linarith only [he]]
  linarith only [sq_nonneg (pair 1 z (n+1)-pair 1 z n)]

theorem smooth (hz : 0 ≤ z) : Fibre.SmoothPath 1 z :=
  plain_smooth (fun _ ha _ => pair_one (mul_nonneg ha hz))

end Stem

end Patterns.Weighted.AxisFlow
