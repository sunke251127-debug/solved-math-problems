import CliffTag

/-! The seven-cell side stays inside the enlarged centre when the two large branches are attached. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Reef
open Shores Books
variable {A B S T X Y : Finset Pt} {D E : List Pt} {s t : Seat}
  {L M : List Panel} {x y : Panel} {P Q Z : Stock} {a m n i j u v : ℕ}
open Rooms Pendants
variable {p : Pt} {g : Pose} {w : Piece}

def Island (D E : List Pt) (s t : Seat) (p : Pt) (w : Piece) (g : Pose) :=
  let U := E.toFinset
  let V := D.toFinset
  let Y := w.1.toFinset.image g.map
  U ⊆ D.toFinset \ (cap s ∪ cap t) ∧ p ∈ V ∧ p ∉ U ∧ U.card=7 ∧ linkedList E=true ∧
    (∀ x ∈ U, ∀ y ∈ V, Adj x y → y ∉ U → y=p) ∧
    w ∈ patterns ∧ Y ⊆ U ∧ (∃ y ∈ Y, Adj p y) ∧ spots (insert p U) Y=w.2.toFinset.image g.map

instance : Decidable (Island D E s t p w g) := by
  unfold Island
  dsimp only
  infer_instance

theorem island (v : Island D E s t p w g) : Yield D.toFinset (D.toFinset \ (cap s ∪ cap t)) 7 1 := by
  obtain ⟨i,a,b,c,d,e,m,r,l,h⟩ := v
  refine ⟨{E.toFinset},by simp,?_⟩
  intro V u
  obtain rfl := mem_singleton.mp u
  refine ⟨mem_read.mpr ⟨c,p,i.trans sdiff_subset,a,b,linked_meets d,e,?_⟩,i⟩
  refine ⟨_,r,l,w,m,r.trans (subset_insert _ _),_,g.chart,?_,?_⟩
  · rw [funext g.action]
  rw [funext g.action,h]



theorem retain (z : Yield A (A \ (S ∪ T)) 7 1)
    (p : Apart (A \ S) X) (q : Apart (A \ T) Y) :
    0<(read (A ∪ X ∪ Y) 7).card := by
  have e : Apart (A \ (S ∪ T)) X := by
    intro x i
    obtain ⟨m,v⟩ := mem_sdiff.mp i
    exact p x (mem_sdiff.mpr ⟨m,fun h => v (mem_union_left _ h)⟩)
  have g : Apart (A \ (S ∪ T)) Y := by
    intro x i
    obtain ⟨m,v⟩ := mem_sdiff.mp i
    exact q x (mem_sdiff.mpr ⟨m,fun h => v (mem_union_right _ h)⟩)
  have t : Yield (A ∪ X ∪ Y) (A \ (S ∪ T)) 7 1 := by
    refine z.extend (subset_union_left.trans subset_union_left) ?_
    intro x i y j
    obtain ⟨c,l⟩ := mem_sdiff.mp j
    rcases mem_union.mp c with o|o
    · exact e _ i _ ((mem_union.mp o).resolve_left l)
    exact g _ i _ o
  exact t.count

def Signal (a : ℕ) (D : List Pt) (s t : Seat) :=
  (a=12 ∧ Yield D.toFinset (D.toFinset \ (cap s ∪ cap t)) 2 5) ∨
  (a=24 ∧ Yield D.toFinset (D.toFinset \ (cap s ∪ cap t)) 7 1)

end Grow.Saddle.Gauge.Reef
end Hex.Honey
