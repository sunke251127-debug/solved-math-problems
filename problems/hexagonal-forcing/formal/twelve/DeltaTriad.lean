import TideTwo

/-! Each trivalent gate contributes three shifted sizes summing to twice the area. No two of the three cancel. Two such gates can lose at most one pair. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
variable {h m n a b c d : ℕ} {X Y U V : Multiset ℕ} {A : Finset Pt}
def Clear (h : ℕ) (X : Multiset ℕ) : Prop :=
  (∀ z ∈ X, 0<z ∧ z<h) ∧ ∀ z ∈ X, ∀ r ∈ X, z+r ≠ h

structure Triple (h : ℕ) (X : Multiset ℕ) : Prop where
  size : X.card=3
  total : X.sum=h+h
  bound : ∀ z ∈ X, 0<z ∧ z<h ∧ z+z ≠ h

theorem Triple.clear (p : Triple h X) : Clear h X := by
  refine ⟨fun z x => ⟨(p.bound z x).1,(p.bound z x).2.1⟩,?_⟩
  obtain ⟨x,y,z,rfl⟩ := Multiset.card_eq_three.mp p.size
  have e := p.total
  have l := p.bound x (by simp)
  have r := p.bound y (by simp)
  have s := p.bound z (by simp)
  simp at e
  intro u i v j
  simp at i j
  omega

theorem Clear.join (p : Clear h X) (q : Clear h Y)
    (f : ∀ u ∈ X, ∀ v ∈ Y, u+v ≠ h) : Clear h (X+Y) := by
  constructor
  · intro z b
    exact (Multiset.mem_add.mp b).elim (p.1 z) (q.1 z)
  intro u i v j
  rcases Multiset.mem_add.mp i with i|i <;> rcases Multiset.mem_add.mp j with j|j
  · exact p.2 _ i _ j
  · exact f _ i _ j
  · rw [add_comm]
    exact f _ j _ i
  · exact q.2 _ i _ j

theorem Triple.remains (p : Triple h (a ::ₘ X)) :
    X.card=2 ∧ Clear h X ∧ ∀ u ∈ X, h<a+u := by
  have r := p.clear
  have n := p.size
  rw [Multiset.card_cons] at n
  have v : X.card=2 := by omega
  have g (z : ℕ) (i : z ∈ X) : z ∈ a ::ₘ X := Multiset.mem_cons_of_mem i
  refine ⟨v,⟨fun z i => r.1 _ (g z i), fun z i t j => r.2 _ (g z i) _ (g t j)⟩,?_⟩
  obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp v
  have e := p.total
  have l := p.bound x (by simp)
  have b := p.bound y (by simp)
  simp at e
  intro u i
  simp at i
  omega

theorem Triple.reduction (p : Triple h X) (q : Triple h Y) :
    Clear h (X+Y) ∨ ∃ x y U V, x+y=h ∧ X=x ::ₘ U ∧ Y=y ::ₘ V ∧
      U.card=2 ∧ V.card=2 ∧ Clear h (U+V) := by
  by_cases f : ∀ x ∈ X, ∀ y ∈ Y, x+y ≠ h
  · exact .inl (p.clear.join q.clear f)
  push Not at f
  obtain ⟨x,i,y,j,e⟩ := f
  obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem i
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem j
  obtain ⟨u,b,k⟩ := p.remains
  obtain ⟨v,c,l⟩ := q.remains
  refine .inr ⟨x,y,U,V,e,rfl,rfl,u,v,b.join c ?_⟩
  intro r i s j
  have w := k r i
  have z := l s j
  omega

end Shores.Delta
end Hex.Honey
