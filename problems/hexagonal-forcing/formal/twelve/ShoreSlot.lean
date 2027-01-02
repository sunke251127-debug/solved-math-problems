import ShoreMove
import TwoSocket

/-! A pair of interface cells and the cells beyond them can be read from the recognized component and its unique pin. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

structure Slot (A S : Finset Pt) (p : Pt) : Prop where
  belongs : p ∈ A
  away : p ∉ S
  face : ∀ x ∈ S, Adj p x
  edge : BoundaryAt A S p

def Hooks (p : Pt) (S X : Finset Pt) :=
    Flag p (S ∪ X) ∧ p ∉ X ∧ ∀ x ∈ X, ¬Adj p x

structure Ray (A S X : Finset Pt) : Prop where
  seen : ∃ p, Side A p (S ∪ X) ∧ (∀ x ∈ S, Adj p x) ∧ (∀ x ∈ X, ¬Adj p x)

theorem Ray.map (r : Ray A S X) (F : Chart c) :
    Ray (A.image F.f) (S.image F.f) (X.image F.f) := by
  obtain ⟨p,h,v,w⟩ := r.seen
  have d := h.move F
  rw [image_union] at d
  refine ⟨F.f p,d,?_,?_⟩
  · intro q m
    obtain ⟨x,b,rfl⟩ := mem_image.mp m
    exact F.adj (v x b)
  intro q m
  obtain ⟨x,b,rfl⟩ := mem_image.mp m
  exact fun g => w x b (F.reflect g)

theorem Ray.equal (a : Ray A S X) (b : Ray A T Y) (e : S ∪ X=T ∪ Y) :
    S=T ∧ X=Y := by
  obtain ⟨p,d,f,g⟩ := a.seen
  obtain ⟨q,j,r,k⟩ := b.seen
  rw [e] at d
  have h := d.pin_eq j
  subst q
  have w := Finset.ext_iff.mp e
  simp only [mem_union] at w
  constructor
  · ext z
    exact ⟨fun i => ((w z).mp (.inl i)).resolve_right (fun m => k _ m (f _ i)),
      fun i => ((w z).mpr (.inl i)).resolve_right (fun m => g _ m (r _ i))⟩
  ext z
  exact ⟨fun i => ((w z).mp (.inr i)).resolve_left (fun m => g _ i (r _ m)),
    fun i => ((w z).mpr (.inr i)).resolve_left (fun m => k _ i (f _ m))⟩

theorem Slot.ray (r : Slot A S p) (s : S ⊆ A) (d : Apart S T)
    (h : Hooks p S X) (u : Apart (A \ S) X) (v : Apart (A \ T) Y)
    (g : Apart X Y) (l : Meets (S ∪ X)) :
    Ray (A ∪ X ∪ Y) S X := by
  refine ⟨p,⟨(union_subset_union s (Subset.refl _)).trans subset_union_left,
    mem_union_left _ (mem_union_left _ r.belongs),
    fun z => (mem_union.mp z).elim r.away h.2.1,l,?_,h.1⟩,r.face,h.2.2⟩
  intro x m y n a b
  have f : y ∉ S := fun i => b (mem_union_left _ i)
  have t : y ∉ X := fun i => b (mem_union_right _ i)
  rcases mem_union.mp m with i|i <;> rcases mem_union.mp n with j|j
  · exact r.edge _ i _ ((mem_union.mp j).resolve_right t) a f
  · exact False.elim (v _ (mem_sdiff.mpr ⟨s i,disjoint_left.mp d.disj i⟩) _ j (.inr a))
  · exact False.elim (u _ (mem_sdiff.mpr ⟨(mem_union.mp j).resolve_right t,f⟩) _ i (.inr a.symm))
  exact False.elim (g _ i _ j (.inr a))

end Shores

end Hex.Honey
