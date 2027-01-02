import ShoreBuild

/-! A detached side survives extension everywhere except at one of its own cells. This applies to all side sizes, not just two. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

variable {n m l : ℕ}

def Yield (A U : Finset Pt) (m n : ℕ) :=
  ∃ F : Finset (Finset Pt), n ≤ F.card ∧ ∀ S ∈ F, S ∈ read A m ∧ S ⊆ U

theorem Yield.count (h : Yield A U m n) : n≤(read A m).card := by
  obtain ⟨W,c,f⟩ := h
  exact c.trans (card_le_card (fun _ i => (f _ i).1))

theorem Yield.widen (h : Yield A U m n) (e : U ⊆ V) : Yield A V m n := by
  obtain ⟨W,c,f⟩ := h
  exact ⟨W,c,fun s i => ⟨(f s i).1,(f s i).2.trans e⟩⟩

theorem Yield.move (h : Yield A U m n) (F : Chart c) :
    Yield (A.image F.f) (U.image F.f) m n := by
  obtain ⟨W,d,v⟩ := h
  have inj : Function.Injective (fun S : Finset Pt => S.image F.f) := by
    intro S T e
    exact (F.unimage S).symm.trans ((congrArg (fun Y => Y.image F.inverse.f) e).trans
      (F.unimage T))
  refine ⟨W.image (fun S => S.image F.f),by rw [card_image_of_injective _ inj];exact d,?_⟩
  intro T i
  obtain ⟨S,q,rfl⟩ := mem_image.mp i
  rw [read_move]
  exact ⟨mem_image_of_mem _ (v S q).1,image_subset_image (v S q).2⟩

theorem Side.extend (h : Side A p S) (u : A ⊆ B) (v : Apart S (B \ A)) : Side B p S := by
  refine ⟨h.sub.trans u,u h.pin,h.away,h.link,?_,h.flag⟩
  intro x i y j d b
  by_cases w : y ∈ A
  · exact h.edge _ i _ w d b
  exact False.elim (v _ i _ (mem_sdiff.mpr ⟨j,w⟩) (.inr d))

theorem Yield.extend (h : Yield A U m n) (u : A ⊆ B) (v : Apart U (B \ A)) :
    Yield B U m n := by
  obtain ⟨W,c,f⟩ := h
  refine ⟨W,c,?_⟩
  intro T i
  obtain ⟨e,g⟩ := f T i
  obtain ⟨w,p,s⟩ := mem_read.mp e
  exact ⟨mem_read.mpr ⟨w,_,s.extend u (fun x a => v x (g a))⟩,g⟩

theorem Yield.sum (h : Yield A U m n) (r : Yield A V m l)
    (d : Disjoint U V) (p : 0<m) : Yield A (U ∪ V) m (n+l) := by
  obtain ⟨R,s,f⟩ := h
  obtain ⟨W,c,g⟩ := r
  have e : Disjoint R W := by
    apply disjoint_left.mpr
    intro S i j
    have q := (mem_read.mp (f S i).1).1
    obtain ⟨x,u⟩ := card_pos.mp (show 0<S.card by omega)
    exact disjoint_left.mp d ((f S i).2 u) ((g S j).2 u)
  refine ⟨R ∪ W,by rw [card_union_of_disjoint e];omega,?_⟩
  intro S i
  rcases mem_union.mp i with j|j
  · exact ⟨(f S j).1,(f S j).2.trans subset_union_left⟩
  exact ⟨(g S j).1,(g S j).2.trans subset_union_right⟩

end Shores

end Hex.Honey
