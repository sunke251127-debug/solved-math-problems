import Patterns.AxisFlowMeanRows
import Patterns.AxisFlowActualCap
import Patterns.AxisFlowMeanTest

/-!
# A necessary failure of the finite mean comparison

This statement uses the original reference level
and both cutoffs. When the large-weight density
test applies, all four orientations reduce to
one strict comparison of conditional means.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Low Switch

variable {P K p r s j n i : ℕ} {c : Center} {u v x y a b z : ℝ}

theorem center_width (c : Center) (hz : 0 ≤ z) :
    (c.atWeight z hz).model.p = (c.p:ℝ) := by
  simp [Center.atWeight,Family.model,Center.p]

theorem mean_contact (hp : 55 ≤ c.p) (hk : 278 ≤ K) (hP : 1 ≤ P) (hc : c.fits P K)
    (hz : 0 ≤ z) (hl : LongWord c) (hg : c.gap z ≤ reference P K z)
    (ha : 0 ≤ firstCoeff P (firstOddAtLeast K) z) (hx : 700 ≤ z/(P:ℝ)^2)
    (ht : reference P K z < 944/1000)
    (hu : 10^28 ≤ z/(P:ℝ)^2 → reference P K z < 1/5) :
    ¬EnoughMean (c.atWeight z hz).model c.p (usable c) (slotsAt c) (orderAt c) := by
  intro he
  have hK : 1 ≤ K := by omega
  have hk' := hk.trans hc.2
  obtain ⟨h,ho,_⟩ := long_contact hP hK hc hp hk' hz hg hl
  subst P
  have hh := long_reserve hP hK hc hp hk' hl hz hg
  have hb := actual_cap hP hK hc hp hk' hl hz hg ha
  have hq := sharp_index hP hK hc hp hk' hl hz hg
  obtain ⟨hr,hs,hd⟩ := slot_range c
  have hj := firstOddAtLeast_odd K
  have hm := firstOddAtLeast_le_of_odd (hc.2.trans hr) ho
  have hf := (split_index hp hj ho hm hq).2
  let m := (c.atWeight z hz).model
  have hw : m.p = (c.p:ℝ) := center_width c hz
  have hw' : 55 ≤ m.p := by rw [hw]; exact_mod_cast hp
  have h₀ := mean_test (K:=K) (bare m) hw hw' rfl hk hx ha ht hu
  have h₁ := mean_at_slot (bare m) hw hw' rfl hj ho hm hf h₀
  obtain ⟨hv,hv'⟩ := boundary_range c hz
  have h₂ : m.boundary = 0 ∨ orderAt c ≤ slotsAt c :=
    hv'.symm.imp_right fun h => by omega
  have hx' : 700 ≤ m.z/m.p^2 := by rw [hw]; exact hx
  have h₃ := enough_rows m hw hh hv ho hx' (ha.trans hb) (by omega) h₂ h₁ hl he
  have hx'' := div_nonneg hz (sq_nonneg (c.p:ℝ))
  apply hg.not_gt
  apply lt_of_le_of_lt (FiniteAxis.le_odd hP hK hz le_rfl (hc.2.trans hr) ho)
  apply lt_of_le_of_lt (target_odd hx'' hr hs hd)
  rw [Center.gap]
  apply target_strict c.k (orderAt c) (long_positive c hz hl)
  rw [word_row c hz (c.k-1),word_row c hz (c.k+1),word_row c hz c.k]
  rw [show c.k-1+degreeShift c=orderAt c-1 by unfold orderAt; omega,
    show c.k-1+rowShift c=slotsAt c-1 by unfold slotsAt; omega,
    show c.k+1+degreeShift c=orderAt c+1 by unfold orderAt; omega,
    show c.k+1+rowShift c=slotsAt c+1 by unfold slotsAt; omega]
  exact h₃

end Patterns.Weighted.AxisFlow
