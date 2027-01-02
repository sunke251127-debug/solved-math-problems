import Patterns.AxisFlowLengthReserve

/-!
# Uniform reserves for a long contact and both adjacent rows

Use the original order and the actual slot count.
The order and slot count differ by at most one.
All required offsets lie inside a single extra slot.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p n r s i j a b d : ℕ} {t u v w x y z : ℝ}

structure LongRange (p n r s : ℕ) : Prop extends Reserve p n r s where
  long : (3*r+4)*p ≤ n
  order_le : s ≤ r+1

def loadFactor (p n s : ℕ) : ℝ := (p:ℝ)*s/n

theorem LongRange.hp (h : LongRange p n r s) : 4 ≤ p :=
  le_trans (by decide) h.width

theorem LongRange.hr (h : LongRange p n r s) : 1 ≤ r+1 := le_trans (by decide) (h.order.trans h.order_le)

theorem LongRange.slots (h : LongRange p n r s) (hi : i ≤ r+1) :
    (i:ℝ) ≤ 9/8*s := by
  have ht := h.near
  have hs := h.order
  have hv : 8*(i:ℝ) ≤ 9*s := by exact_mod_cast (by omega : 8*i ≤ 9*s)
  linarith only [hv]

theorem LongRange.room (h : LongRange p n r s) (hi : i ≤ r+1) (ha : a ≤ p) :
    Room p (r+1) n i a :=
  ((reserve_long h.long).step (by simpa using ha : a ≤ 0+p)).fewer hi

theorem LongRange.room_all (h : LongRange p n r s) (hi : i ≤ r+2) :
    Room p (r+1) n i 0 := (reserve_long h.long).fewer hi

theorem LongRange.leftover (h : LongRange p n r s) :
    4*((r+1)*p+s) ≤ n := by
  have hp := h.width
  have hr := h.near
  have hs := h.order
  have h₁ := Nat.mul_le_mul_right p (by omega : 278*(r+1) ≤ 280*s)
  have h₂ := Nat.mul_le_mul_right s hp
  have h₃ := Nat.mul_le_mul_right (p*s) hp
  rw [show 278*(r+1)*p=278*((r+1)*p) by ring,show 280*s*p=280*(p*s) by ring] at h₁
  rw [show p*(p*s)=p^2*s by ring] at h₃
  have := h.toReserve.length
  omega

theorem LongRange.small (h : LongRange p n r s) : loadFactor p n s ≤ 1/4 := by
  have hn := h.toReserve.positive
  have hh : (p:ℝ)*s ≤ ((r+1:ℕ):ℝ)*p :=
    by exact_mod_cast (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right p h.order_le :
      p*s ≤ (r+1)*p)
  have ht : 4*(((r+1:ℕ):ℝ)*p+s) ≤ n := by exact_mod_cast h.leftover
  rw [loadFactor,div_le_iff₀ (by positivity)]
  linarith only [ht,hh,Nat.cast_nonneg (α:=ℝ) s]

theorem LongRange.load_pos (h : LongRange p n r s) : 0 < loadFactor p n s := by
  have hp : 0 < p := le_trans (by decide) h.width
  have hs : 0 < s := le_trans (by decide) h.order
  have hn := h.toReserve.positive
  unfold loadFactor
  positivity

end Patterns.Weighted.AxisFlow
