import Patterns.AxisFlowMeanFinite
import Patterns.AxisPressureFloors
import Patterns.AxisWords

/-!
# Testing the monomer bound at the first odd column

A back contact gives the first loss test directly
from the reference. Only weights beyond the finite
range need the stronger density estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low AxisPressure Switch

variable {P K p r s j n i : ℕ} {u v x y a b z : ℝ}

theorem low_loss_floor (hk : 278 ≤ K) (ht : 0 ≤ x) (hr : x ≤ 1)
    (hy : reference p K z < 996/1000*(1-x)) :
    x < ((firstOddAtLeast K:ℝ)+1)*loss (firstOddAtLeast K) (z/(p:ℝ)^2) := by
  by_contra! hh
  apply hy.not_ge
  apply le_min
  · linarith only [ht,scale_floor hk]
  exact mul_le_mul (scale_floor (hk.trans (le_firstOddAtLeast K))) (sub_le_sub_left hh _)
    (sub_nonneg.mpr hr) ((by norm_num : (0:ℝ) ≤ 996/1000).trans
      (scale_floor (hk.trans (le_firstOddAtLeast K))))

theorem mean_test {Z : ℝ} (m : Model Z) (hp : m.p = (p:ℝ)) (hw : 55 ≤ m.p)
    (hb : m.boundary = 0) (hk : 278 ≤ K) (hx : 700 ≤ m.z/(p:ℝ)^2)
    (hc : 0 ≤ firstCoeff p (firstOddAtLeast K) m.z)
    (hl : reference p K m.z < 944/1000)
    (hu : 10^28 ≤ m.z/(p:ℝ)^2 → reference p K m.z < 1/5) :
    monomers m (firstOddAtLeast K) ≤ 3/2*m.p := by
  have hj := hk.trans (le_firstOddAtLeast K)
  have ho := firstOddAtLeast_odd K
  rcases le_total (m.z/(p:ℝ)^2) (10^28) with ht|ht
  · have h := low_loss_floor hk (by norm_num : (0:ℝ) ≤ 1/50) (by norm_num)
      (hl.trans_le (by norm_num))
    rw [← hp] at hx ht h
    exact finite_mean m hp hw hb hj ho hx ht h
  have h := low_loss_floor hk (by norm_num : (0:ℝ) ≤ 79/100) (by norm_num)
    ((hu ht).trans_le (by norm_num))
  rw [← hp] at h
  exact (large_mean m hp hw hb hj ho hc h.le).trans (by linarith)

end Patterns.Weighted.AxisFlow
