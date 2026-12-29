import Patterns.AxisFlowLooseFiveExtreme

/-!
# All nonnegative activities from width four

Combine the linear and large-activity bounds at
widths four and five with the smaller score threshold
already available for wider words.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Low AxisPressure

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

theorem four_all (hp : 1 ≤ P) (hw : P ≤ 54) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hc : c.fits P K) (hl : 4 ≤ c.p) (hh : 10^160 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : reference P K z < c.gap z := by
  rcases le_or_gt 6 c.p with he|he
  · exact six_all hp hw hk hu hc he (le_trans (by norm_num : 10^40 ≤ (10:ℕ)^160) hh) hz hi
  rcases le_total z (6000000000000*c.k) with ht|ht
  · exact narrow_linear hp hk hu hc hl (by omega) hh hz ht hi
  exact strip_extreme hp (hc.1.trans (by omega)) hk hu hc hl
    (le_trans (by norm_num : 1000000000 ≤ (10:ℕ)^160) hh) hz ht

theorem four_window (hp : 4 ≤ P) (hw : P ≤ 54) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hJ : 10^160 ≤ J+1) : valid P K = LongPattern.window P K J := by
  have hp' : 1 ≤ P := by omega
  have hm := le_trans (by norm_num : 125 ≤ (10:ℕ)^160) hJ
  have hj := (odd_le_succ K).trans (by omega : K+1 ≤ J)
  refine Set.Subset.antisymm (LongPattern.valid_subset hp' hk hj) ?_
  intro z hz
  apply (valid_iff hp' hk hz.1).mpr
  intro c hc hi
  rcases le_or_gt c.k J with hs|hs
  · exact (LongPattern.window_iff hp' hk hj hz.1).mp hz c hc hs hi
  exact (four_all hp' hw hk hu hc (hp.trans hc.1) (hJ.trans hs) hz.1 hi).le

end Patterns.Weighted.AxisFlow
