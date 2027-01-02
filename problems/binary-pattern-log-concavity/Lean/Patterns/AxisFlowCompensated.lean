import Patterns.AxisFlowTwinBoost
import Patterns.AxisFlowLongCap

/-!
# An explicit length band free of contacts at all weights

Restore the neighboring orders after the comparison
at equal order. The odd reference is evaluated at
z/p² itself. Even slots already have a strict bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {P K k p n r s j : ℕ} {c : Center} {x z : ℝ}

theorem twin_common {Z : ℝ} (m : Model Z) (hp : 4 ≤ p)
    (ho : r%2=1) (hl : (3*r+4)*p ≤ n) (hs : s ≤ r+1) (hc : Compensated p n s) :
    Common m p n r s (loss r (m.z/(p:ℝ)^2)) := by
  obtain ⟨j,rfl⟩ : ∃ j, r=2*j+1 := ⟨r/2,by omega⟩
  have hr : 1 ≤ 2*j+2 := by omega
  have hp' : 1 ≤ p := by omega
  have ha : Room p (2*j+2) n (2*j+2) 0 := (reserve_long hl).fewer (by omega)
  have he := twin_boost m hp hr (by omega : 2*j ≤ 2*j+2) ha hs hc
  have hf := tier_pos m hp' (ha.fewer (by omega : 2*j ≤ 2*j+2)) (show s ≤ 2*(2*j+2) by omega)
  have hg := tier_pos m hp' ha (show s ≤ 2*(2*j+2) by omega)
  exact le_trans (mul_le_of_le_one_left (mul_pos hf hg).le
    (show 1-(p:ℝ)/(8*n) ≤ 1 from sub_le_self _ (by positivity))) he

theorem compensated_odd (hp : 4 ≤ c.p) (hl : LongWord c)
    (hw : Compensated c.p (usable c) (orderAt c)) (ho : slotsAt c%2=1) (hz : 0 ≤ z) :
    oddGap (slotsAt c) (z/(c.p:ℝ)^2) < c.gap z := by
  obtain ⟨hr,hs,ht⟩ := slot_range c
  have hh := twin_common (c.atWeight z hz).model hp ho
    (n:=usable c) hl (by omega : orderAt c ≤ slotsAt c+1) hw
  exact (target_odd (div_nonneg hz (sq_nonneg _)) hr hs ht).trans_lt
    (word_diagonal c hz hp hl hh)

theorem compensated_strict (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 49 ≤ c.p) (hl : LongWord c)
    (hw : Compensated c.p (usable c) (orderAt c)) (hz : 0 ≤ z) :
    reference P K z < c.gap z := by
  rcases Nat.mod_two_eq_zero_or_one (slotsAt c) with he|ho
  · exact (FiniteAxis.le_flat hc.2 P z).trans_lt (long_even hp hl he hz)
  exact (FiniteAxis.le_odd hP hK hz hc.1 (hc.2.trans (slot_range c).1) ho).trans_lt
    (compensated_odd (by omega) hl hw ho hz)

theorem long_lower (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 49 ≤ c.p) (hl : LongWord c) (hz : 0 ≤ z)
    (hg : c.gap z ≤ reference P K z) :
    (orderAt c-1)*(c.p-1)*(c.p-3) < 12*usable c :=
  lt_of_not_ge fun hw => hg.not_gt (compensated_strict hP hK hc hp hl hw hz)

end Patterns.Weighted.AxisFlow
