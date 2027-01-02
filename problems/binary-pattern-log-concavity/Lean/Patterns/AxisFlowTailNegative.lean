import Patterns.AxisFlowTailFloor
import Patterns.AxisPressureNegative

/-!
# An odd test below the uniform score floor

An odd score close to a selected trial index
supplies an upper bound for the reference.
Rescale by the starting width before comparing
with the width used by the center.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_negative_odd (h : 124 ≤ k) (hk : k ≤ j) (hj : j ≤ k+1) (ho : j%2=1)
    (hx : (k:ℝ)^2/36 ≤ x) : oddGap j x < -1/40 := by
  have hh : (124:ℝ) ≤ k := by exact_mod_cast h
  have ha : 0 < ((k:ℝ)-3)/6 := by linarith only [hh]
  have hu : ((k:ℝ)-3)/6*(((k:ℝ)-3)/6+1) < x := by linarith only [hx]
  apply lt_trans (oddGap_strict (show 1 ≤ j by omega) (by positivity) hu)
  have he : (124:ℝ) ≤ j := by exact_mod_cast h.trans hk
  have hs : 9/10 ≤ scale 1 j := by
    rw [scale,le_div_iff₀ (by positivity)]
    linarith only [he]
  have ht := mul_lt_mul_of_pos_left (trial_large h hj ho)
    (show 0 < (j:ℝ)+1 by positivity)
  rw [oddGap]
  linarith only [hs,mul_le_mul_of_nonneg_left
    (show 1-((j:ℝ)+1)*loss j (((k:ℝ)-3)/6*(((k:ℝ)-3)/6+1)) ≤ -1/24 by
      linarith only [ht,he]) (by unfold scale; positivity : 0 ≤ scale 1 j)]

theorem tail_negative (hp : 1 ≤ P) (hk : 1 ≤ K) (hw : P ≤ p)
    (hs : K*P ≤ 268*p) (hz : 0 ≤ z) (ht : 2000 ≤ z/(p:ℝ)^2) :
    reference P K z < -1/40 := by
  let k := max K 124
  have hl : k*P ≤ 268*p := by
    unfold k
    rcases le_total K 124 with he|he
    · rw [max_eq_right he]
      omega
    rwa [max_eq_left he]
  have hc : (k:ℝ)*P ≤ 268*p := by exact_mod_cast hl
  have hu : 0 < p := hp.trans hw
  rw [le_div_iff₀ (by positivity)] at ht
  have hx : (k:ℝ)^2/36 ≤ z/(P:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [ht,pow_le_pow_left₀ (by positivity) hc 2,sq_nonneg (p:ℝ)]
  have ho := firstOddAtLeast_odd k
  have hh : K ≤ k := le_max_left _ _
  exact lt_of_le_of_lt (FiniteAxis.le_odd hp hk hz (le_refl P)
    (hh.trans (le_firstOddAtLeast k)) ho)
    (tail_negative_odd (le_max_right _ _) (le_firstOddAtLeast k) (odd_le_succ k) ho hx)

end Patterns.Weighted.AxisFlow
