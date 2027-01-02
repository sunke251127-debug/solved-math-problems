import Patterns.AxisFlowBiSeparation

/-!
# The first cutoff beyond width four

At width four the separated minor gives a gap bound for every
positive score. At the first cutoff this excludes every width-four
center, independently of the word length and the nonnegative weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {c : Center} {z : ℝ}

theorem apart_at_four (hp : c.p=4) (hz : 0 ≤ z) :
    ApartRows (c.atWeight z hz).model c.p := by
  rw [hp]
  exact Bi.apart_four _

theorem gap_four (hp : c.p=4) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(4*((c.k:ℝ)+1)*z) ≤ (c.k:ℝ)^2*10*c.gap z := by
  have hf : factor c.p=10 := by rw [factor,hp]; norm_num
  rw [← hf]
  exact apart_gap (by omega) hz (apart_at_four hp hz) hi

theorem first_four_strict (hp : c.p=4) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 1 1 z < c.gap z :=
  first_apart_strict hz (apart_at_four hp hz) hi

theorem first_five_iff (hz : 0 ≤ z) : z ∈ valid 1 1 ↔
    ∀ c : Center, 5 ≤ c.p → FirstCheck c z → reference 1 1 z ≤ c.gap z := by
  rw [first_check_iff hz]
  constructor
  · exact fun h c _ => h c
  intro h c hc
  by_cases hp : 5 ≤ c.p
  · exact h c hp hc
  have h₄ := hc.width
  have hk := hc.score
  have hi := ((c.three_iff hz (by omega)).mp hc.supported).2.1
  exact (first_four_strict (by omega) hz hi).le

end Patterns.Weighted.AxisFlow
