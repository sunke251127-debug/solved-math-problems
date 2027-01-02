import Patterns.AxisFlowInner

/-!
# Extra length for the three smallest widths

Reserve eight units per order when the width is
below four. A physical step still costs only p.
For p at least four this is the old room condition.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p R n i j a b c s d : ℕ}

def DeepRoom (p R n i a : ℕ) : Prop := a+i*p+2*R*max p 4 ≤ n

theorem DeepRoom.basic (h : DeepRoom p R n i a) : Room p R n i a := by
  unfold DeepRoom at h
  unfold Room
  rw [Nat.add_mul,← Nat.add_assoc]
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2*R) (le_max_left p 4)) _) h

theorem Room.deep (h : Room p R n i a) (hp : 4 ≤ p) : DeepRoom p R n i a := by
  unfold DeepRoom
  rw [max_eq_left hp,Nat.add_assoc,← Nat.add_mul]
  exact h

theorem DeepRoom.earlier (h : DeepRoom p R n i a) (he : b ≤ a) : DeepRoom p R n i b := by
  unfold DeepRoom at *
  omega

theorem DeepRoom.fewer (h : DeepRoom p R n i a) (he : j ≤ i) : DeepRoom p R n j a := by
  have := Nat.mul_le_mul_right p he
  unfold DeepRoom at *
  omega

theorem DeepRoom.step (h : DeepRoom p R n (i+1) a) (he : b ≤ a+p) :
    DeepRoom p R n i b := by
  unfold DeepRoom at *
  rw [Nat.add_mul,one_mul] at h
  omega

theorem DeepRoom.le (h : DeepRoom p R n i a) : a ≤ n := h.basic.le

theorem DeepRoom.last (ha : DeepRoom p R n i a) (hb : b ≤ a+i*p) :
    DeepRoom p R n 0 b := by
  unfold DeepRoom at *
  rw [zero_mul]
  omega

theorem DeepRoom.jump (ha : DeepRoom p R n (i+2*j) a) :
    DeepRoom p R n i (a+j*p) := by
  unfold DeepRoom at *
  rw [Nat.add_mul,Nat.mul_assoc 2] at ha
  omega

end Patterns.Weighted.AxisFlow
