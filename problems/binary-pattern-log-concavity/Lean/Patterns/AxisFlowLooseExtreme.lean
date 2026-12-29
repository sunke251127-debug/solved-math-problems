import Patterns.AxisFlowLooseRatio

/-!
# Strict comparison far above the first retained odd column

The odd-column upper bound is linear in the
weight. A separation by a factor of 32 between
the indices pays for the weight term in the
three-column ratio.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Low AxisPressure

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

theorem loose_odd (ho : j%2=1) (hj : 32*(j+2) ≤ k)
    (hx : 1000*((k:ℝ)+1)*(j+2) ≤ x) :
    oddGap j x < ((k:ℝ)+1)*(1-(2784+152/5*(x/(k:ℝ)^2))) := by
  have hp : 0 < k := by omega
  have hh : 32*((j:ℝ)+2) ≤ k := by exact_mod_cast hj
  have hk : (64:ℝ) ≤ k := by exact_mod_cast (show 64 ≤ k by omega)
  have ht : 0 < ((k:ℝ)+1)*(j+2) := by positivity
  have hl : 0 ≤ x := by linarith only [ht,hx]
  have hm : ((k:ℝ)+1)*(j+2) ≤ (k:ℝ)^2/30 := by
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (k:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg k),hk]
  have hv := mul_le_mul_of_nonneg_right hm (show 0 ≤ x/(k:ℝ)^2 by positivity)
  have hr : (k:ℝ)^2*(x/(k:ℝ)^2)=x := by field_simp
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ (j:ℝ)+2 by positivity)
  linarith only [odd_upper ho (by omega : j ≤ k+1) hl,hx,hv,hr,ht]

theorem loose_extreme (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hw : 6 ≤ c.p) (hh : 1000000000 ≤ c.k) (hs : 32*(firstOddAtLeast K+2) ≤ c.k)
    (hz : 0 ≤ z) (ht : 1000*((c.k:ℝ)+1)*((firstOddAtLeast K:ℝ)+2) ≤ z/(P:ℝ)^2) :
    reference P K z < c.gap z := by
  have ho := firstOddAtLeast_odd K
  apply lt_of_le_of_lt (FiniteAxis.le_odd hp hk hz (le_refl P) (le_firstOddAtLeast K) ho)
  exact (loose_odd ho hs ht).trans_le (loose_gap hp hc.1 hw hh hz)

end Patterns.Weighted.AxisFlow
