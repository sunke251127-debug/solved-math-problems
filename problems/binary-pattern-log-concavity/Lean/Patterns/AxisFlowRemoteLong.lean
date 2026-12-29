import Patterns.AxisFlowCompactLong

/-!
# Long crossings at very large weights

The upper bound for the actual index is conditional
on the length. It follows from the activity shift
at a long row and does not apply to shorter rows.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch

variable {P K k p n j r s : ℕ} {c : Center} {x y z t a b d e f g m u v w : ℝ}

def remoteLong (P K : ℕ) (c : Center) (z : ℝ) : Prop :=
  c.p=P ∧ slotsAt c%2=1 ∧ firstOddAtLeast K ≤ slotsAt c ∧
  25*(slotsAt c+2) < 27*(firstOddAtLeast K+2) ∧
  (orderAt c-1)*(c.p-1)*(c.p-3) < 12*usable c ∧
  0 < firstCoeff c.p (slotsAt c) z ∧
  (slotsAt c=firstOddAtLeast K ∨ usable c < 2*orderAt c*(slotsAt c+2))

theorem remote_long (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hc : c.p ≤ 54) (ha : 0 < firstCoeff P (firstOddAtLeast K) z)
    (h : remoteObstacle P K c z) (hl : LongWord c) : remoteLong P K c z := by
  have hK : 1 ≤ K := by omega
  have hs := h.1.1.2.2.1.1
  have hg := h.1.1.2.2.1.2.2.le
  have hw := h.2.2.1
  have ht := h.1.2.1
  have hu : 3*(c.p:ℝ) ≤ z := by
    have hp' : (1:ℝ) ≤ P := by exact_mod_cast hp
    have hc' : (c.p:ℝ) ≤ 54 := by exact_mod_cast hc
    rw [lt_div_iff₀ (by positivity)] at ht
    linarith only [hc',ht,show (1:ℝ) ≤ (P:ℝ)^2 from one_le_pow₀ hp']
  have hz := h.1.1.1.1
  have h₄ : 4 ≤ c.p := by omega
  obtain ⟨he,ho,hb⟩ := loaded_contact hp hK hs h₄ hl hz hu hg
  have hr := firstOddAtLeast_le_of_odd (hs.2.trans (slot_range c).1) ho
  have hx := index_cap hp hK hs h₄ hl ho hz hg
  have hy := Nat.mul_le_mul_right (slotsAt c-firstOddAtLeast K) (Nat.mul_le_mul_left 3 hw)
  have hv := loaded_coefficient hp (by omega : 50 ≤ K) (by omega : 10*(P+2) ≤ K)
    hs hz he ho ha.le
  exact ⟨he,ho,hr,by omega,hb,ha.trans_le hv,(index_window hp hK hs h₄ hl ho hz hg).2⟩

end Patterns.Weighted.AxisFlow
