import DeltaExcess

/-! The possible excess totals are zero, three, four and six. The four-entry case is exactly one lost complementary pair. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
variable {h m n a b c d : ℕ} {X Y U V : Multiset ℕ} {A : Finset Pt}
def Torn (h : ℕ) (X Y Z : Multiset ℕ) : Prop :=
  ∃ x y U V, x+y=h ∧ X=x ::ₘ U ∧ Y=y ::ₘ V ∧ U.card=2 ∧ V.card=2 ∧ Z=U+V

theorem double (p : Triple A.card X) (q : Triple A.card Y) (f : Echo A (X+Y)) :
    (variation A=6 ∧ Seen A (X+Y)) ∨
    (variation A=4 ∧ ∃ Z, Seen A Z ∧ Torn A.card X Y Z) := by
  rcases p.reduction q with g|⟨x,y,U,V,e,rfl,rfl,u,v,g⟩
  · have t := f.reveal g
    exact .inl ⟨by rw [t.total,Multiset.card_add,p.size,q.size],t⟩
  have r := (f.cancel e).reveal g
  exact .inr ⟨by rw [r.total,Multiset.card_add,u,v],_,r,x,y,U,V,e,rfl,rfl,u,v,rfl⟩

theorem Seen.shift {B : Finset Pt} (s : Seen A X) (k : A.card=B.card)
    (z : ∀ m, (read A m).card=(read B m).card) : Seen B X := by
  intro m
  have v := s m
  simp only [excess,k,z] at v
  exact v

theorem empty (e : Echo A 0) : Seen A 0 :=
  e.reveal (by simp [Clear])

theorem single (p : Triple A.card X) (f : Echo A X) :
    variation A=3 ∧ Seen A X :=
  ⟨(f.reveal p.clear).total.trans p.size,f.reveal p.clear⟩

end Shores.Delta
end Hex.Honey
