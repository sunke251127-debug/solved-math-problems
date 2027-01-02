import Patterns.AxisFlowLooseExtreme

/-!
# All weights for the intermediate widths

The discrete exclusion overlaps the linear
activity range in the integral estimate. The
window ceiling therefore works globally, even
when the first-order cap is unbounded.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Low AxisPressure

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

theorem loose_above (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 11990)
    (hc : c.fits P K) (hw : 6 ≤ c.p) (hh : 1000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : 20000000*c.k ≤ z/(c.p:ℝ)^2) :
    reference P K z < c.gap z := by
  have hj := odd_le_succ K
  have hm : (1000000000:ℝ) ≤ c.k := by exact_mod_cast hh
  have he : (firstOddAtLeast K:ℝ) ≤ 11991 :=
    by exact_mod_cast (show firstOddAtLeast K ≤ 11991 by omega)
  apply loose_extreme hp hk hc hw hh (by omega) hz
  apply le_trans _ (div_le_div_of_nonneg_left hz (by positivity : 0 < (P:ℝ)^2)
    (pow_le_pow_left₀ (Nat.cast_nonneg P) (Nat.cast_le.mpr hc.1) 2))
  linarith only [ht,hm,mul_le_mul_of_nonneg_left he (show 0 ≤ (c.k:ℝ)+1 by positivity)]

theorem middle_all (hp : 1 ≤ P) (hw : P ≤ 54) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hc : c.fits P K) (hl : 18 ≤ c.p) (hh : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : reference P K z < c.gap z := by
  rcases le_total (z/(c.p:ℝ)^2) (20000000*c.k) with ht|ht
  · exact tail_eighteen hp hw hk hu hc hl hh hz ht hi
  exact loose_above hp hk (by omega) hc (by omega) (by omega) hz ht

theorem middle_exact (hp : 18 ≤ P) (hw : P ≤ 54) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hJ : 1000000000000000000 ≤ J+1) :
    valid P K = LongPattern.window P K J := by
  have hp' : 1 ≤ P := by omega
  have hj := (odd_le_succ K).trans (by omega : K+1 ≤ J)
  refine Set.Subset.antisymm (LongPattern.valid_subset hp' hk hj) ?_
  intro z hz
  apply (valid_iff hp' hk hz.1).mpr
  intro c hc hi
  rcases le_or_gt c.k J with hs|hs
  · exact (LongPattern.window_iff hp' hk hj hz.1).mp hz c hc hs hi
  exact (middle_all hp' hw hk hu hc (hp.trans hc.1) (hJ.trans hs) hz.1 hi).le

theorem middle_low (hp : 18 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 89) :
    valid P K = LongPattern.window P K 999999999999999999 := by
  rcases lt_or_ge P 55 with hl|hl
  · exact middle_exact hp (by omega) hk (by omega) (by norm_num)
  exact tail_low hl hk hu

end Patterns.Weighted.AxisFlow
