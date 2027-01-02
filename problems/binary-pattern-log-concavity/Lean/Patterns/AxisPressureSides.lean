import Patterns.AxisPressureOffsetSeparate
import Patterns.AxisPressureNegative
import Patterns.SlopeOptimal
import Patterns.AxisFlowFirst

/-!
# Quantitative tests on either side of the excluded interval

A later departure inherits an upper bound on the value at
the intervening valid point. An earlier recovery instead
has a lower bound from the logarithmic drop. Both use just
one comparison with the adjacent word lengths.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Axis AxisBand LocalAxis

variable {P K : ℕ} {z b : ℝ} {c : Center}

theorem high_value (hp : 1 ≤ P) (hk : 278 ≤ K) (hz : 0 < z)
    (hd : drop P (firstOddAtLeast K) z < 3/100) :
    966/1000 < reference P K z := by
  have he := (drop_bounds hp hz (firstOddAtLeast_odd K)).1
  have hh := scale_floor (show 278 ≤ firstOddAtLeast K from hk.trans (le_firstOddAtLeast K))
  apply lt_min
  · linarith only [scale_floor hk]
  change 966/1000 < oddBranch P (firstOddAtLeast K) z
  linarith only [he,hd,hh]

theorem low_value (hp : 1 ≤ P) (hv : b ∈ valid P K)
    (hl : 756*((max P 55:ℕ):ℝ)^2 ≤ b) (hz : b ≤ z) :
    reference P K z < 944/1000 := by
  have hp' := le_max_left P 55
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hl
  obtain ⟨_,hx,he⟩ := fourth_trial.profile_bound (le_max_right P 55) hl
  exact (Slope.antitone P K hb.le hz).trans_lt ((valid_profile hp hb hv hp' hx).trans_lt he)

theorem positive_limit (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hc : c.fits P K) (hz : 0 ≤ z) (hs : 124 ≤ c.k)
    (he : c.gap z ≤ reference P K z) (hg : 0 ≤ c.gap z) :
    z/(c.p:ℝ)^2 < (c.k:ℝ)^2/36 :=
  lt_of_not_ge fun h => (negative_reference hp hk hc.1 hc.2 hs hz h).not_ge (hg.trans he)

theorem long_center (hp : 1 ≤ P) (hk : 278 ≤ K) (hc : c.fits P K) (hz : 0 ≤ z)
    (hl : 55 ≤ c.p) (he : c.gap z ≤ reference P K z) :
    278 ≤ c.k ∧ 2*c.k+c.p ≤ c.n+2 ∧ 0 < Space.coeff c c.k 1 := by
  have hh : 1 ≤ K := by omega
  have hu : 8 ≤ c.p := by omega
  have ht := (AxisFlow.length hp hh hz hc hu he).2
  unfold Recovery.total at ht
  exact ⟨hk.trans hc.2,by omega,AxisFlow.first_hit hp hh hz hc hu he⟩

end Patterns.Weighted.AxisPressure
