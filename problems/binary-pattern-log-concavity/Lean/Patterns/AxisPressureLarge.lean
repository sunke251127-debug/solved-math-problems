import Patterns.AxisPressureBudget
import Patterns.AxisPressureUpper

/-!
# A necessary crossing condition at large weights

This conclusion concerns every valid point, irrespective
of the score cutoff. At smaller pattern cutoffs one can
use length parameter 55 in the same test.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Axis AxisBand LocalAxis

variable {P K p : ℕ} {z : ℝ}

theorem large_failure (hp : 1 ≤ P) (hl : P ≤ p) (ht : 55 ≤ p)
    (hz : 2000*(p:ℝ)^2 ≤ z) (hd : drop P (firstOddAtLeast K) z ≤ 1/4) :
    bulk P z < reference P K z := by
  have hp' : 0 < p := by omega
  have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hu : 2000 ≤ z/(P:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg P) (by exact_mod_cast hl) 2) (by norm_num)) hz
  obtain ⟨_,hx,he⟩ := trial_profile ht hz
  exact (bulk_le hp hz' hl hx).trans_lt (he.trans (large_reference hp hu hd))

theorem large_drop (hp : 1 ≤ P) (hz : 2000*((max P 55:ℕ):ℝ)^2 ≤ z)
    (hv : z ∈ valid P K) : 1/4 < drop P (firstOddAtLeast K) z := by
  have hm : 55 ≤ max P 55 := le_max_right _ _
  have ht : 0 < max P 55 := by omega
  by_contra! hd
  exact (large_failure hp (le_max_left _ _) hm hz hd).not_ge
    (valid_bound hp (lt_of_lt_of_le (by positivity) hz) hv)

end Patterns.Weighted.AxisPressure
