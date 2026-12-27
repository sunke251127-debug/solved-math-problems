import Patterns.AxisFlowShortProduct
import Patterns.AxisFlowShortOdd

/-!
# An exclusion for short words at large activity

The sufficient activity uses the original starting
width and the first retained odd score. The word
being tested can have a much larger width or score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low

variable {P K k j p : ℕ} {x y z A B : ℝ} {c : Center}

theorem short_quotient (hp : 1 ≤ P) (hw : P ≤ p) (hk : 1 ≤ k) (hz : 0 ≤ z)
    (h : dimerScale p k*A ≤ pairCeiling p k z*B^2) :
    A/B^2 ≤ 174+19/10*(z/(P:ℝ)^2/(k:ℝ)^2) := by
  by_cases he : B=0
  · rw [he,zero_pow (by decide : 2 ≠ 0),div_zero]
    positivity
  have hp' : 0 < P := hp
  have hk' : 0 < k := hk
  have hw' : 0 < p := hp.trans hw
  have hh : 0 < dimerScale p k := by unfold dimerScale; positivity
  have hu : A/B^2 ≤ 174+19/10*(z/(p:ℝ)^2/(k:ℝ)^2) := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hh
    apply h.trans
    unfold pairCeiling dimerScale
    exact le_of_eq (by field_simp; ring)
  apply hu.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left hz (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hw) 2))
    (by positivity)) (by norm_num))

theorem short_strict (hP : 1 ≤ P) (hc : c.fits P K) (hp : 55 ≤ c.p) (hk : 278 ≤ c.k)
    (hn : ShortWord c) (hz : 0 ≤ z)
    (hx : 85*((c.k:ℝ)+1)*((firstOddAtLeast K:ℝ)+2) ≤ z/(P:ℝ)^2) :
    reference P K z < c.gap z := by
  have hj := (odd_le_succ K).trans (Nat.add_le_add_right hc.2 1)
  unfold reference
  apply lt_of_le_of_lt (min_le_right _ _)
  apply lt_of_lt_of_le (odd_beyond hk (firstOddAtLeast_odd K) hj hx)
  have hh := short_quotient hP hc.1 c.hk hz (short_product hp hk hn hz)
  unfold Center.gap
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1) (by positivity)

theorem short_contact (hP : 1 ≤ P) (hc : c.fits P K) (hp : 55 ≤ c.p) (hk : 278 ≤ c.k)
    (hn : ShortWord c) (hz : 0 ≤ z) (hg : c.gap z ≤ reference P K z) :
    z/(P:ℝ)^2 < 85*((c.k:ℝ)+1)*((firstOddAtLeast K:ℝ)+2) :=
  lt_of_not_ge fun hx => hg.not_gt (short_strict hP hc hp hk hn hz hx)

end Patterns.Weighted.AxisFlow
