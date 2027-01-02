import Patterns.AxisFlowSharpIndex

/-!
# When the actual odd score exceeds the reference index

The stronger quadratic window also forces the cutoff
well above the starting width whenever the two odd
indices are different. No upper bound on z is used.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {P K p r s j n i : ℕ} {c : Center} {u v x y a b z : ℝ}

theorem sharp_index (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hl : LongWord c)
    (hz : 0 ≤ z) (hg : c.gap z ≤ reference P K z) :
    3*(slotsAt c-firstOddAtLeast K)*c.p^2 < 13*(slotsAt c+2) := by
  have hh := long_reserve hP hK hc hp hk hl hz hg
  have ho := (long_contact hP hK hc hp hk hz hg hl).2.1
  obtain ⟨hr,hs,ht⟩ := slot_range c
  have hj := firstOddAtLeast_odd K
  have hm := firstOddAtLeast_le_of_odd (hc.2.trans hr) ho
  by_contra! hw
  have he := hh.common (c.atWeight z hz).model ho hl (by omega)
  have hx := (FiniteAxis.le_odd hP hK hz hc.1 (le_firstOddAtLeast K) hj).trans
    (hh.pay hj ho hm hz hw)
  have hy := target_odd (div_nonneg hz (sq_nonneg
    (effective c.p (usable c) (orderAt c) (slotsAt c*c.p)))) hr hs ht
  exact hg.not_gt ((hx.trans hy).trans_lt (word_diagonal c hz (by omega) hl he))

theorem split_index (hp : 55 ≤ p) (hj : j%2=1) (hr : r%2=1) (hm : j ≤ r)
    (hh : 3*(r-j)*p^2 < 13*(r+2)) :
    (r=j ∨ 20*(p+2) ≤ j) ∧ 200*(r+1) ≤ 201*(j+1) := by
  have hv := Nat.mul_le_mul_right (3*(r-j)) (Nat.pow_le_pow_left hp 2)
  rw [Nat.mul_comm (p^2)] at hv
  rw [show (55:ℕ)^2=3025 by decide] at hv
  have ht : 55*p ≤ p^2 := by nlinarith only [Nat.mul_le_mul_right p hp]
  by_cases he : j=r
  · exact ⟨.inl he.symm,by omega⟩
  have hd : 2 ≤ r-j := by omega
  have hl := Nat.mul_le_mul_right (p^2) (by omega : 6 ≤ 3*(r-j))
  exact ⟨.inr (by omega),by omega⟩

end Patterns.Weighted.AxisFlow
