import Patterns.AxisFlowLoadedEven
import Patterns.AxisFlowCompensated
import Patterns.AxisFlowProfileRise
import Patterns.AxisFlowRemoteObstacle

/-!
# Width and parity at a long contact

The width and parity restrictions are independent of
the upper bound on the cutoff. Once those are known,
the first coefficient propagates directly to the row
at every sufficiently large score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch

variable {P K k p n j r s : ℕ} {c : Center} {x y z t a b d e f g m u v w : ℝ}

theorem loaded_contact (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hw : 4 ≤ c.p) (hl : LongWord c) (hz : 0 ≤ z) (hu : 3*(c.p:ℝ) ≤ z)
    (hg : c.gap z ≤ reference P K z) :
    c.p=P ∧ slotsAt c%2=1 ∧
    (orderAt c-1)*(c.p-1)*(c.p-3) < 12*usable c := by
  have ho := (Nat.mod_two_eq_zero_or_one (slotsAt c)).resolve_left fun he =>
    hg.not_gt ((FiniteAxis.le_flat hc.2 P z).trans_lt (loaded_even hw hl he hz (.inr hu)))
  have he := (hc.1.eq_or_lt.resolve_right fun hx =>
    hg.not_gt (wider_odd hp hk hc hx hw hl ho hz)).symm
  refine ⟨he,ho,lt_of_not_ge fun hh => ?_⟩
  exact hg.not_gt ((FiniteAxis.le_odd hp hk hz hc.1 (hc.2.trans (slot_range c).1) ho).trans_lt
    (compensated_odd hw hl hh ho hz))

theorem loaded_coefficient (hp : 1 ≤ P) (hk : 50 ≤ K)
    (hu : 10*(P+2) ≤ K) (hc : c.fits P K) (hz : 0 ≤ z)
    (he : c.p=P) (ho : slotsAt c%2=1)
    (ha : 0 ≤ firstCoeff P (firstOddAtLeast K) z) :
    firstCoeff P (firstOddAtLeast K) z ≤ firstCoeff c.p (slotsAt c) z := by
  rw [he]
  have hj := le_firstOddAtLeast K
  exact coeff_rise hp hz (hk.trans hj) (hu.trans hj) ha
    (firstOddAtLeast_le_of_odd (hc.2.trans (slot_range c).1) ho)

end Patterns.Weighted.AxisFlow
