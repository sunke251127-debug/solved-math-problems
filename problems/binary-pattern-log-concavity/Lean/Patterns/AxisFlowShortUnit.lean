import Patterns.AxisFlowShortCounts
import Patterns.AxisFlowShortCombine
import Patterns.AxisFamilies

/-!
# Strict exclusion at the shortest lengths

This statement uses the actual width, score and weight.
They need not be equal to the starting cutoffs. A
vanishing neighbor is handled before dividing by a count.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis

variable {Z : ℝ} {P K p n k i j r s t : ℕ} {c : Center} {x z e : ℝ}

theorem unit_gap (ht : 2 ≤ t) (hp : t ≤ c.p) (hk : 2 ≤ c.k)
    (hx : 0 ≤ x) (hu : x ≤ 1) (hz : 0 ≤ z)
    (hl : 2 ≤ (c.p:ℝ)*x) (hn : (c.n:ℝ)*x ≤ 2*(c.k:ℝ)-2)
    (ha : 16*((c.k:ℝ)+2)*rowError c t x z ≤ 1) : 1 < c.gap z := by
  have hk' : (1:ℝ) ≤ c.k := by exact_mod_cast c.hk
  by_cases h : c.three
  · have hm := ((c.three_iff hz (by omega)).mp h).2.1
    have he : 0 ≤ rowError c t x z := allowance_nonnegative hu hz _ _ _
    have hb := (sub_pos.mp (short_fourth hk' he ha).1).le
    have hl' := (bounds_at ht hp hk hx hu hz hl hn hb (i:=c.k-1) le_rfl (by omega)).2
    have hm' := (bounds_at ht hp hk hx hu hz hl hn hb (i:=c.k) (by omega) (by omega)).1
    have hr' := (bounds_at ht hp hk hx hu hz hl hn hb (i:=c.k+1) (by omega) le_rfl).2
    obtain ⟨hj,hw,h₁,h₂⟩ := neighbors_degree c
    rw [h₁] at hm'
    rw [h₂] at hr'
    exact short_combine hk' he ha (c.row_nonneg _ hz) hm (c.row_nonneg _ hz)
      (LongPattern.shift_nonnegative _ _ _) hl' hm' hr' (short_margin c.n (by omega) hw)
  have hr : c.row z (c.k+1) = 0 := le_antisymm
    (le_of_not_gt fun hh => h ((c.support_fixed hz (by omega) _).mp hh)) (c.row_nonneg _ hz)
  simp only [Center.gap,hr,mul_zero,zero_div,sub_zero,mul_one]
  linarith only [hk']

theorem row_error_large (ht : 2 ≤ t) (hp : t ≤ c.p) (hk : 2 ≤ c.k)
    (hx : 0 ≤ x) (hu : x ≤ 1) (hz : 0 ≤ z)
    (hl : 2 ≤ (c.p:ℝ)*x) (hn : (c.n:ℝ)*x ≤ 2*(c.k:ℝ)-2)
    (hg : c.gap z ≤ reference P K z) : 1 < 16*((c.k:ℝ)+2)*rowError c t x z := by
  have hr : reference P K z < 1 := by simpa using reference_lt P K 0 z
  exact lt_of_not_ge fun h => (hg.trans_lt hr).not_ge (unit_gap ht hp hk hx hu hz hl hn h).le

end Patterns.Weighted.AxisFlow
