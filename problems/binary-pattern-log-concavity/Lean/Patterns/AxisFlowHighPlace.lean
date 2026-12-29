import Patterns.AxisFlowHighContact

/-!
# Permitted offsets of a long row

The binomial order can vary from zero to s.
Reserve enough space for the two additional
orders appearing in a second moment.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

def HighPlace (p r i a : ℕ) : Prop := i ≤ r+1 ∧ a+i*p ≤ (r+1)*p

theorem high_origin (p : ℕ) (hi : i ≤ r+1) : HighPlace p r i 0 :=
  ⟨hi,by rw [zero_add]; exact Nat.mul_le_mul_right p hi⟩

theorem HighPlace.drop (ha : HighPlace p r i a) (hj : j ≤ i) : HighPlace p r j a :=
  ⟨hj.trans ha.1,(Nat.add_le_add_left (Nat.mul_le_mul_right p hj) a).trans ha.2⟩

theorem HighPlace.earlier (ha : HighPlace p r i a) (hd : d ≤ a) : HighPlace p r i d :=
  ⟨ha.1,(Nat.add_le_add_right hd _).trans ha.2⟩

theorem HighPlace.step (ha : HighPlace p r (i+1) a) (hd : d ≤ a+p) :
    HighPlace p r i d := by
  obtain ⟨hi,hh⟩ := ha
  rw [Nat.succ_mul] at hh
  exact ⟨by omega,by omega⟩

theorem HighPlace.pair (ha : HighPlace p r (i+2) a) : HighPlace p r i (a+p) :=
  (ha.step le_rfl).drop (by omega)

theorem HighPlace.room (ha : HighPlace p r i a) (H : HighRange p n r s) :
    Room p (r+1) n i a := by
  have hh := ha.2
  have ht := H.long
  unfold Room
  rw [Nat.add_mul,Nat.mul_assoc 2 (r+1) p]
  rw [show (3*r+4)*p=3*((r+1)*p)+p by ring] at ht
  omega

theorem HighRange.row_pos (H : HighRange p n r s) (m : Model Z) (ha : HighPlace p r i a)
    (hh : h ≤ s+1) : 0 < tier m p n i a h := by
  have hu := H.upper
  exact tier_pos m H.p_pos (ha.room H) (by omega)

end Patterns.Weighted.AxisFlow
