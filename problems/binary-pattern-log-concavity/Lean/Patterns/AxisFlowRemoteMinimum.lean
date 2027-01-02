import Patterns.AxisFlowRemoteActivity

/-!
# The lower cutoff at a remote exit

The first-order cap allows little width between the
two iterates. For a starting parameter at most 17,
both the small and the large exponent regimes force
a larger width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

theorem remote_minimum (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hz : 0 ≤ z) (ht : 10^32 < z/(P:ℝ)^2) (hr : reference P K z < 137/1000)
    (ha : 0 ≤ firstCoeff P (firstOddAtLeast K) z) : 18 ≤ P := by
  by_contra! hu
  have hs : P ≤ 17 := by omega
  have hm : (P:ℝ) ≤ 17 := by exact_mod_cast hs
  have hj := hk.trans (le_firstOddAtLeast K)
  have ho := firstOddAtLeast_odd K
  have hy := coord_mem hp hz
  obtain ⟨he,hf⟩ := remote_coordinate hp hz ht
  have hh := remote_product_cap hp hz ho ha
  have hn : 0 < z/(P:ℝ)^2 := by linarith only [ht]
  have hl := (remote_upper hy he (by omega : P ≤ 54) hj ha).1
  dsimp only at hh
  rcases le_or_gt ((firstOddAtLeast K:ℝ)*lower (firstOddAtLeast K) (coord P z)) 21 with hx|hx
  · have hv := remote_product_lower hy he hn hf (by omega : P ≤ 54) hj ho ha hx
      (by norm_num : 2003/1000*(21:ℝ) ≤ 421/10) remote_exp_large
      (by norm_num : (19:ℝ) ≤ 56) (by norm_num)
    linarith only [hh,hm,hl,hv]
  have hd := remote_active hk hn.le hr
  have hv : 9999/10000 ≤ 1-coord P z := by linarith only [he]
  have hw := mul_le_mul hv hx.le (by norm_num) (by linarith only [hv])
  have hb := mul_le_mul hw hd.le (by norm_num) (by linarith only [hw])
  linarith only [hb,hh,hm,hl]

theorem remote_start (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (ha : 0 ≤ firstCoeff P (firstOddAtLeast K) z) (h : remoteExit P K c z) : 18 ≤ P :=
  remote_minimum hp hk h.1.1.1 h.2.1 (h.1.2.2.1.2.2.ge.trans_lt h.2.2.1) ha

end Patterns.Weighted.AxisFlow
