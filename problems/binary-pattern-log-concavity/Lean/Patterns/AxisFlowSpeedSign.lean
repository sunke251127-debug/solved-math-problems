import Patterns.AxisFlowSpeedCount
import Patterns.AxisFlowDilationBack
import Patterns.AxisFlowDilationAhead
import Patterns.AxisFlowOnlyShort

/-!
# Positive linear coefficients on every remaining short row

At the preceding length the bound applies to the
central count itself. At the next length its mass
is at least the current mass and the same margin remains.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n i k t : ℕ} {c : Center} {z x y : ℝ}

theorem back_speed (h : Below c) (hk : 132 ≤ c.k) (hn : 2 ≤ c.n) (hz : 0 ≤ z)
    (hi : 0 < c.row z c.k) : 1/10 ≤ backSpeed c z := by
  have ht : 4*(c.n-1-offset c) ≤ 3*(slotsAt c*c.p) := by
    unfold Below usable at h
    omega
  have he := speed_counts (n:=c.n-1) (by omega) hz hk ht
  rw [Nat.sub_add_cancel c.hn,show counts c z c.n c.k = c.row z c.k from rfl] at he
  apply le_of_mul_le_mul_right _ hi
  rw [backSpeed,backShift,lengthRatio,sub_mul,mul_assoc,div_mul_cancel₀ _ hi.ne']
  linarith only [he]

theorem forward_speed {p u v : ℝ} (hp : 0 < p) (hu : 0 ≤ u) (hv : 0 < v)
    (he : 21/10*u ≤ p*(u-v)) : 1/10*v ≤ ((p-2)*u-p*v) := by
  have ht : v ≤ u := sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (le_trans (by positivity : 0 ≤ 21/10*u) he) hp)
  linarith only [he,ht,hv]

theorem ahead_speed (h : Below c) (hk : 132 ≤ c.k) (hz : 0 ≤ z)
    (hi : 0 < c.row z c.k) : 1/10 ≤ aheadSpeed c z := by
  have hh : 0 < (c.p:ℝ) := Nat.cast_pos.mpr c.hp
  have hm : 0 ≤ counts c z (c.n+1) c.k :=
    (resize c (c.n+1) (by omega)).row_nonneg _ hz
  have hl : 4*(c.n-offset c) < 3*(slotsAt c*c.p) := h
  have ht := speed_counts c.hn hz hk hl.le
  have he := forward_speed hh hm hi ht
  apply le_of_mul_le_mul_right _ hi
  rw [aheadSpeed,aheadShift,lengthRatio,sub_mul,mul_assoc,div_mul_cancel₀ _ hi.ne']
  exact he

end Patterns.Weighted.AxisFlow
