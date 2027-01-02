import Patterns.AxisFlowCompensated

/-!
# The excess above the first retained odd score

Combine the new lower bound on length with the
upper bound for a higher odd slot count. This
replaces a width factor by a quadratic one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis

variable {P K k p n r s j : ℕ} {c : Center} {x z : ℝ}

theorem excess_odd (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 49 ≤ c.p) (hl : LongWord c) (hz : 0 ≤ z)
    (hg : c.gap z ≤ reference P K z) :
    (slotsAt c-firstOddAtLeast K)*(c.p-1)*(c.p-3) < 48*(slotsAt c+4) := by
  have hh := long_lower hP hK hc hp hl hz hg
  obtain ⟨he,_,ho,hu,_⟩ := long_remainder hP hK hc hp hl hz hg
  obtain ⟨ha,hb,hc'⟩ := slot_range c
  have hj := firstOddAtLeast_le_of_odd (hc.2.trans ha) ho
  have hw := (index_window hP hK hc (by omega) hl ho hz hg).1
  by_cases hj' : slotsAt c = firstOddAtLeast K
  · rw [hj',Nat.sub_self,zero_mul,zero_mul]; omega
  have hd : 1 ≤ slotsAt c-firstOddAtLeast K := by omega
  have hn := Nat.mul_le_mul_left (3*P) hd
  have hq : 6 ≤ slotsAt c := by omega
  have hv : orderAt c*(slotsAt c+2) ≤ (orderAt c-1)*(slotsAt c+4) := by
    have h : orderAt c=orderAt c-1+1 := by omega
    conv_lhs => rw [h]
    rw [Nat.add_mul,one_mul,Nat.mul_add,Nat.mul_add]
    omega
  by_contra! hm
  have h₁ := Nat.mul_lt_mul_of_pos_left hh hd
  have h₂ := Nat.mul_lt_mul_of_pos_left hw (by decide : 0 < 12)
  nlinarith only [h₁,h₂,Nat.mul_le_mul_left 48 hv,Nat.mul_le_mul_left (orderAt c-1) hm]

theorem first_from_width (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 49 ≤ c.p) (hl : LongWord c) (hz : 0 ≤ z)
    (hg : c.gap z ≤ reference P K z)
    (hw : 24*(firstOddAtLeast K+6) ≤ (c.p-1)*(c.p-3)) :
    slotsAt c = firstOddAtLeast K := by
  have hh := excess_odd hP hK hc hp hl hz hg
  have ho := (long_remainder hP hK hc hp hl hz hg).2.2.1
  have he := firstOddAtLeast_le_of_odd (hc.2.trans (slot_range c).1) ho
  have ha := firstOddAtLeast_odd K
  by_contra h
  have hd : 2 ≤ slotsAt c-firstOddAtLeast K := by omega
  have hv := Nat.mul_le_mul_left (slotsAt c-firstOddAtLeast K) hw
  have ht := Nat.mul_le_mul_right (24*(firstOddAtLeast K+4)) hd
  rw [Nat.mul_assoc] at hh
  have hf : 24*(firstOddAtLeast K+6) = 24*(firstOddAtLeast K+4)+48 := by omega
  rw [hf,Nat.mul_add] at hv
  omega

end Patterns.Weighted.AxisFlow
