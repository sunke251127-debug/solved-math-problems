import Patterns.AxisFlowEffective

/-!
# Reserve at a possible long contact

The uncompensated part of the long-word range
has more than three quarters of its length left
after paying for all slots and the binomial order.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {P K p r s j n i : ℕ} {c : Center} {u v x y a b z : ℝ}

structure Reserve (p n r s : ℕ) : Prop where
  width : 55 ≤ p
  order : 278 ≤ s
  near : r ≤ s+1
  cost : (s-1)*(p-1)*(p-3) ≤ 12*n

theorem reserve_credit (hp : 55 ≤ p) (hs : 278 ≤ s) :
    12*p^2*s ≤ 13*((s-1)*(p-1)*(p-3)) := by
  rw [Nat.mul_assoc 12]
  have h₁ : 277*s ≤ 278*(s-1) := by omega
  have h₂ : 54*p ≤ 55*(p-1) := by omega
  have h₃ : 52*p ≤ 55*(p-3) := by omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
  rw [show 277*s*(54*p)*(52*p)=777816*(p^2*s) by ring,
    show 278*(s-1)*(55*(p-1))*(55*(p-3))=840950*((s-1)*(p-1)*(p-3)) by ring] at h
  omega

theorem Reserve.length (h : Reserve p n r s) : p^2*s ≤ 13*n := by
  have h₀ := reserve_credit h.width h.order
  rw [Nat.mul_assoc 12] at h₀
  have := h.cost
  omega

theorem Reserve.cover (h : Reserve p n r s) : 52*(r*p+s) ≤ p^2*s := by
  have hr := h.near
  have hs := h.order
  have hp := h.width
  have h₁ := Nat.mul_le_mul_right p (by omega : 278*r ≤ 279*s)
  have h₂ := Nat.mul_le_mul_right s hp
  have h₃ := Nat.mul_le_mul_right (p*s) hp
  rw [show 278*r*p=278*(r*p) by ring,show 279*s*p=279*(p*s) by ring] at h₁
  rw [show p*(p*s)=p^2*s by ring] at h₃
  omega

theorem Reserve.four (h : Reserve p n r s) : 4*(r*p+s) ≤ n := by
  have := h.length
  have := h.cover
  omega

theorem Reserve.positive (h : Reserve p n r s) : 0 < n := by
  have := h.four
  have := h.order
  omega

theorem Reserve.allow (h : Reserve p n r s) : Allowance p n s (r*p) := by
  have := h.four
  have := h.order
  have := h.width
  exact allowance (by omega) (by omega) h.cost (by omega)

theorem long_reserve (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hl : LongWord c)
    (hz : 0 ≤ z) (hg : c.gap z ≤ reference P K z) :
    Reserve c.p (usable c) (slotsAt c) (orderAt c) := by
  obtain ⟨hr,hs,ht⟩ := slot_range c
  exact ⟨hp,hk.trans hs,by omega,(long_lower hP hK hc (by omega) hl hz hg).le⟩

end Patterns.Weighted.AxisFlow
