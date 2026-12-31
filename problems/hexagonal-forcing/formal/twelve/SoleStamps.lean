import SoleSlice

/-! The order of the two outer sides is irrelevant. Their residues and that of the central side have only five possible patterns. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Single
open World Delta
variable {D : World} {k r h a b c u v w x y z n m : ℕ} {X : Multiset ℕ}

def Stamps (a b c x y z : ℕ) : Prop :=
  (8*a)%35=x ∧ (8*b)%35=y ∧ (8*c)%35=z

theorem inverse35 (t : ℕ) : t%35=(22*((8*t)%35))%35 := by
  rw [Nat.mul_mod_mod,← mul_assoc,show 22*8=175+1 by rfl,add_mul,one_mul]
  omega

theorem stamp_sum (p : Slice h r a b c) :
    (8*a)%35+(8*b)%35+(8*c)%35=2+4*r := by
  have q := p.size
  have d := p.lower
  have e := p.upper
  have g := p.sum
  have w := p.stamp1
  have u := p.stamp2
  have f := p.stamp3
  have l : 35*(8*a/35+8*b/35+8*c/35+6)+((8*a)%35+(8*b)%35+(8*c)%35)=
      35*(16*(h/35)+4*r)+(2+4*r) := by
    omega
  have small : (8*a)%35+(8*b)%35+(8*c)%35 < 35 := by omega
  have same : 8*a/35+8*b/35+8*c/35+6=16*(h/35)+4*r := by omega
  rw [same] at l
  omega

theorem sorted_codes (l : 2≤r) (u : r≤3)
    (p : r=2 → x=0) (q : x≤2) (f : 4≤y ∧ y≤2*r+1)
    (j : 4≤z ∧ z≤2*r+1) (o : y≤z) (w : x+y+z=2+4*r) :
    (r=2 ∧ (x=0 ∧ y=5 ∧ z=5)) ∨
    (r=3 ∧ ((x=0 ∧ y=7 ∧ z=7) ∨ (x=1 ∧ y=6 ∧ z=7) ∨
      (x=2 ∧ y=5 ∧ z=7) ∨ (x=2 ∧ y=6 ∧ z=6))) := by
  rcases (show r=2 ∨ r=3 by omega) with v|v
  · exact .inl ⟨v,p v,by omega,by omega⟩
  refine .inr ⟨v,?_⟩
  rcases (show x=0 ∨ x=1 ∨ x=2 by omega) with e|e|e
  · exact .inl ⟨e,by omega,by omega⟩
  · exact .inr (.inl ⟨e,by omega,by omega⟩)
  rcases (show y=5 ∨ y=6 by omega) with d|d
  · exact .inr (.inr (.inl ⟨e,d,by omega⟩))
  exact .inr (.inr (.inr ⟨e,d,by omega⟩))

theorem sorted_stamps (p : Slice h r a b c) (o : (8*b)%35≤(8*c)%35) :
    (r=2 ∧ Stamps a b c 0 5 5) ∨
    (r=3 ∧ (Stamps a b c 0 7 7 ∨ Stamps a b c 1 6 7 ∨
      Stamps a b c 2 5 7 ∨ Stamps a b c 2 6 6)) := by
  exact sorted_codes p.lower p.upper p.stamp0 p.stamp1 p.stamp2 p.stamp3 o (stamp_sum p)

theorem switch (p : Slice h r a b c) : Slice h r a c b :=
  ⟨p.lower,p.upper,p.size,by rw [Nat.add_right_comm a c b];exact p.sum,
   p.first,p.third,p.second,p.stamp0,p.stamp1,p.stamp3,p.stamp2,
   fun x y z => (p.avoid x z y).symm⟩

end Shores.Single
end Hex.Honey
