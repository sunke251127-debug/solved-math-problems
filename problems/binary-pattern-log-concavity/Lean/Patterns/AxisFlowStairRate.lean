import Patterns.AxisFlowStairCounts

/-!
# Opposite derivative signs at adjacent lengths

These inequalities are valid even when the shorter
row vanishes. Only the denominator at the current
length has to be positive.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n i k t : ℕ} {c : Center} {z x y : ℝ}

theorem back_rate (hp : 24 ≤ c.p) (hs : 2 ≤ i+degreeShift c) (hn : 2 ≤ c.n)
    (hl : c.n ≤ (i+degreeShift c-1)*c.p) (hz : 0 < z) (hi : 0 < c.row z i) :
    rateChange c (c.n-1) i z ≤ 0 := by
  have ht := count_order hp hs (by omega : 1 ≤ c.n-1) (by omega) hz
  rw [Nat.sub_add_cancel c.hn,show counts c z c.n i = c.row z i from rfl,marked_mean hz hi] at ht
  apply le_of_mul_le_mul_right _ hi
  rw [rateChange_mul c _ hi,zero_mul]
  apply le_of_mul_le_mul_right _ hi
  linarith only [ht]

theorem ahead_rate (hp : 24 ≤ c.p) (hs : 2 ≤ i+degreeShift c)
    (hl : c.n+1 ≤ (i+degreeShift c-1)*c.p) (hz : 0 < z) (hi : 0 < c.row z i) :
    0 ≤ rateChange c (c.n+1) i z := by
  have ht := count_order hp hs c.hn hl hz
  rw [show counts c z c.n i = c.row z i from rfl,marked_mean hz hi] at ht
  apply le_of_mul_le_mul_right _ hi
  rw [rateChange_mul c _ hi,zero_mul]
  apply le_of_mul_le_mul_right _ hi
  linarith only [ht]

theorem rim_bounds (hp : 24 ≤ c.p) (hs : 2 ≤ i+degreeShift c) (hn : 2 ≤ c.n)
    (hl : c.n+1 ≤ (i+degreeShift c-1)*c.p) (hz : 0 < z) (hi : 0 < c.row z i) :
    backTerm c z i ≤ rim c c.n i z/c.row z i ∧
    -(rim c (c.n+1) i z/c.row z i) ≤ aheadTerm c z i := by
  have ht : (2:ℝ) ≤ c.p := by exact_mod_cast (show 2 ≤ c.p by omega)
  unfold backTerm aheadTerm
  constructor
  · exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (back_rate hp hs hn (by omega) hz hi))
  linarith only [mul_nonneg (sub_nonneg.mpr ht) (ahead_rate hp hs hl hz hi)]

end Patterns.Weighted.AxisFlow
