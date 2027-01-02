import Patterns.AxisFlowCentralDiagonal
import Patterns.AxisFlowWordGap

/-!
# Strict exclusion in the middle band for odd slot counts

The central count is strictly positive. Insert the
change of binomial order before comparing to the
reference at the original two cutoffs.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch Joint

variable {Z : ℝ} {P K p n r s : ℕ} {c : Center} {z e : ℝ}

theorem Central.positive (h : Central p n r s) (m : Model Z) :
    0 < tier m p n r 0 s := by
  have hs := h.order
  have hr := h.right
  exact ((h.reserve.fewer (by omega : r ≤ r+7)).mass_pos m h.width (by omega) (by omega)).1

theorem Central.restore (h : Central p n r s) (m : Model Z)
    (he : tier m p n (r-1) 0 s*tier m p n (r+1) 0 s ≤ (1+e)*tier m p n r 0 s^2) :
    ((s:ℝ)+1)*(tier m p n (r-1) 0 (s-1)*tier m p n (r+1) 0 (s+1)) <
      (s:ℝ)*(1+e)*tier m p n r 0 s^2 := by
  linarith only [h.diagonal m,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) s)]

def CentralWord (c : Center) := Central c.p (usable c) (slotsAt c) (orderAt c)

theorem central_word (hp : 55 ≤ c.p) (hk : 278 ≤ c.k)
    (hl : 3*(slotsAt c*c.p) ≤ 4*usable c) (hu : usable c ≤ (3*slotsAt c+4)*c.p) :
    CentralWord c := by
  obtain ⟨hr,hs,ht⟩ := slot_range c
  exact ⟨hp,hk.trans hs,by omega,by omega,hl,hu⟩

theorem central_target (h : CentralWord c) (hz : 0 ≤ z)
    (he : let m := (c.atWeight z hz).model
          tier m c.p (usable c) (slotsAt c-1) 0 (orderAt c)*
            tier m c.p (usable c) (slotsAt c+1) 0 (orderAt c) ≤
          (1+e)*tier m c.p (usable c) (slotsAt c) 0 (orderAt c)^2) :
    target c.k (orderAt c) e < c.gap z := by
  have hk := c.hk
  unfold CentralWord at h
  have hb : 0 < c.row z c.k := by
    rw [word_row c hz]
    exact h.positive (c.atWeight z hz).model
  rw [Center.gap]
  apply target_strict c.k (orderAt c) hb
  rw [word_row c hz (c.k-1),word_row c hz (c.k+1),word_row c hz c.k]
  rw [show c.k-1+degreeShift c=orderAt c-1 by unfold orderAt; omega,
    show c.k-1+rowShift c=slotsAt c-1 by unfold slotsAt; omega,
    show c.k+1+degreeShift c=orderAt c+1 by unfold orderAt; omega,
    show c.k+1+rowShift c=slotsAt c+1 by unfold slotsAt; omega]
  exact h.restore (c.atWeight z hz).model he

theorem central_odd (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (h : CentralWord c) (ho : slotsAt c%2=1) (hz : 0 ≤ z) :
    reference P K z < c.gap z := by
  obtain ⟨hr,hs,ht⟩ := slot_range c
  apply (FiniteAxis.le_odd hP hK hz hc.1 (hc.2.trans hr) ho).trans_lt
  apply (target_odd (div_nonneg hz (sq_nonneg (c.p:ℝ))) hr hs ht).trans_lt
  apply central_target h hz
  unfold CentralWord at h
  exact h.odd (c.atWeight z hz).model ho

end Patterns.Weighted.AxisFlow
