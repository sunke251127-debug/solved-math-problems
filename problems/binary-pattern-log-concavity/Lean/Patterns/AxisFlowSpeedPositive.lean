import Patterns.AxisFlowSpeedSign
import Patterns.AxisFlowSpeedReserve

/-!
# Strict mass factors at a supported length minimum

The positive upper neighbor leaves enough letters
for a walk without doubles at the lower neighbor.
This works also with a nonzero orientation offset.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n i k t : ℕ} {c : Center} {z x y : ℝ}

theorem space_positive (hz : 0 < z) (hi : 0 < c.row z i)
    (hn : offset c+(i+degreeShift c)+(i+rowShift c) ≤ c.n) :
    0 < spaceAt c z i := by
  have hh := strict_paid (Nat.cast_nonneg (α:=ℝ) (boundary c)) hz.le c.hp hn
  change ((c.p:ℝ)-2)*z*atLength marked c c.n i z <
      ((c.n:ℝ)-offset c-↑(i+degreeShift c:ℕ)-↑(i+rowShift c:ℕ)+1)*atLength main c c.n i z at hh
  rw [original _ _ hz.le,mul_assoc _ z,marked_mean hz hi] at hh
  unfold spaceAt available required
  apply lt_of_mul_lt_mul_right _ hi.le
  linarith only [hh]

theorem shorter_room (hp : 2 ≤ c.p) (hz : 0 < z) (hs : Supported c z) :
    0 < spaceAt c z (c.k-1) := by
  have hl := (c.support_fixed hz.le hp _).mp hs.2.2
  have hk := c.hk
  have he := (slot_range c).2.2
  unfold slotsAt orderAt at he
  apply space_positive hz hs.1
  unfold offset
  split <;> omega

theorem factor_strict {f q : ℕ → ℝ}
    (hl : 0 < f (k-1)) (hr : 0 ≤ f (k+1))
    (ha : 0 ≤ q (k-1)) (hb : 0 < q k) (hc : 0 ≤ q (k+1)) :
    0 < factorAt k f q :=
  add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hl.le ha) (mul_nonneg hr hc))
    (mul_pos hb (add_pos_of_pos_of_nonneg hl hr))

end Patterns.Weighted.AxisFlow
