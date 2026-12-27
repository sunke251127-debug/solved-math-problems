import Patterns.AxisFlowInsideBoost

/-!
# The middle band at fixed binomial order

The lower endpoint reserves seven extra slots.
At the upper endpoint the loss to the unmatched
single is still covered by the interior sum.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Switch

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

structure Central (p n r s : ℕ) : Prop where
  width : 55 ≤ p
  order : 278 ≤ s
  left : s ≤ r+1
  right : r ≤ s+1
  lower : 3*(r*p) ≤ 4*n
  upper : n ≤ (3*r+4)*p

theorem Central.reserve (h : Central p n r s) : Inside p n (r+7) 0 s := by
  have ht := h.order
  have hr := h.left
  have hh := Nat.mul_le_mul_right p (show 100*(r+7)+47*s ≤ 50*(3*r) by omega)
  rw [Nat.add_mul,mul_assoc 50,mul_assoc 3] at hh
  have hn := h.lower
  unfold Inside
  omega

theorem Central.paid (h : Central p n r s) : Compensated p n s := by
  have hs := h.order
  have hr := h.right
  have hp := h.width
  have ht : 37*p ≤ (p-1)*(p-3) := by
    have := Nat.mul_le_mul_right (p-3) (by omega : 54 ≤ p-1)
    omega
  unfold Compensated
  calc
    12*n ≤ 12*((3*r+4)*p) := Nat.mul_le_mul_left 12 h.upper
    _ = 12*(3*r+4)*p := (Nat.mul_assoc _ _ _).symm
    _ ≤ (s-1)*37*p := Nat.mul_le_mul_right _ (by omega)
    _ = (s-1)*(37*p) := Nat.mul_assoc _ _ _
    _ ≤ (s-1)*((p-1)*(p-3)) := Nat.mul_le_mul_left _ ht
    _ = (s-1)*(p-1)*(p-3) := (Nat.mul_assoc _ _ _).symm

theorem Central.odd (h : Central p n r s) (m : Model Z) (ho : r%2=1) :
    tier m p n (r-1) 0 s*tier m p n (r+1) 0 s ≤
    (1+loss r (m.z/(p:ℝ)^2))*tier m p n r 0 s^2 := by
  obtain ⟨j,rfl⟩ : ∃ j, r=2*j+1 := ⟨r/2,by omega⟩
  have hs := h.order
  have hr := h.right
  exact (h.reserve.fewer (by omega : 2*j+4 ≤ 2*j+1+7)).boost
    m h.width (by omega) (by omega) h.paid

end Patterns.Weighted.AxisFlow
