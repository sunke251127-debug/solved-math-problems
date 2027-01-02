import Patterns.AxisFlowRemoteIndex

/-!
# Simultaneous restrictions on the high-weight alternative

The score cutoff is finite in this branch. No such
restriction is asserted for the actual score of a
violating center.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

def remoteRegion (P K : ℕ) (z : ℝ) : Prop :=
  let j := (firstOddAtLeast K:ℝ)
  let t := z/(P:ℝ)^2
  18 ≤ P ∧ j < Real.exp 129 ∧ 10^32 < t ∧ (j+1)^2 ≤ 129^2*t ∧ 1600*t < j^2

theorem remote_parameters (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hu : P ≤ 54) (ha : 0 ≤ firstCoeff P (firstOddAtLeast K) z)
    (hz : 0 ≤ z) (hx : 10^32 < z/(P:ℝ)^2) (hr : reference P K z < 137/1000) :
    remoteRegion P K z := by
  have hm : (P:ℝ) ≤ 54 := by exact_mod_cast hu
  have hn : 0 < z/(P:ℝ)^2 := by linarith only [hx]
  have hj := hk.trans (le_firstOddAtLeast K)
  have ho := firstOddAtLeast_odd K
  have hy := coord_mem hp hz
  obtain ⟨he,hf⟩ := remote_coordinate hp hz hx
  have hh := remote_product_cap hp hz ho ha
  have hl := (remote_upper hy he hu hj ha).1
  dsimp only at hh
  have hb := hh.trans (by linarith only [hm,hl] :
    (P:ℝ)+1+upper (firstOddAtLeast K) (coord P z) ≤ 55001/1000)
  have ht := remote_twenty hy he hn hf hu hj ho ha (hb.trans (by norm_num))
  have hd := remote_active hk hn.le hr
  obtain ⟨hs,hq⟩ := remote_size_bounds he ht hd hb
  obtain ⟨h₁,h₂⟩ := remote_index hy he hn hf hu hj ho ha hs hq
  exact ⟨remote_minimum hp hk hz hx hr ha,h₁,hx,h₂,remote_ceiling hy hn hf ht⟩

theorem remote_range (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hc : c.p < 55) (ha : 0 ≤ firstCoeff P (firstOddAtLeast K) z) (h : remoteExit P K c z) :
    remoteRegion P K z :=
  remote_parameters hp hk (h.1.2.2.1.1.1.trans (by omega : c.p ≤ 54)) ha
    h.1.1.1 h.2.1 (h.1.2.2.1.2.2.ge.trans_lt h.2.2.1)

theorem remote_cutoff (h : remoteRegion P K z) : (K:ℝ) < Real.exp 129 :=
  lt_of_le_of_lt (Nat.cast_le.mpr (le_firstOddAtLeast K)) h.2.1

end Patterns.Weighted.AxisFlow
