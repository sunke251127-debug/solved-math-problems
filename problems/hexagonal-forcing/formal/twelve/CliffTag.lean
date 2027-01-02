import WrenTip

/-! One extra measurement in a normalized branch. The same test works for all three nested side lengths. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Cliff
open Shores Books Rooms Pendants
variable {A B S T X Y : Finset Pt} {D E : List Pt} {s t : Seat}
  {L M N : List Panel} {x y : Panel} {P Q Z : Stock} {a m n i j u v f : ℕ}

variable {p : Pt} {g : Pose} {w : Piece} {C : List Seat}
def Spot (m : ℕ) (D E : List Pt) (p : Pt) (w : Piece) (g : Pose) :=
  let U := E.toFinset
  let V := basePair.toFinset ∪ D.toFinset
  let Y := w.1.toFinset.image g.map
  U ⊆ D.toFinset ∧ p ∈ V ∧ p ∉ U ∧ U.card=m ∧ linkedList E=true ∧
    (∀ x ∈ U, ∀ y ∈ V, Adj x y → y ∉ U → y=p) ∧
    w ∈ patterns ∧ Y ⊆ U ∧ (∃ y ∈ Y, Adj p y) ∧ spots (insert p U) Y=w.2.toFinset.image g.map

instance : Decidable (Spot m D E p w g) := by
  unfold Spot
  dsimp only
  infer_instance

theorem one (v : Spot m D E p w g) : Yield (basePair.toFinset ∪ D.toFinset) D.toFinset m 1 := by
  obtain ⟨i,a,b,c,d,e,m,r,s,t⟩ := v
  refine ⟨{E.toFinset},by simp,?_⟩
  intro V u
  obtain rfl := mem_singleton.mp u
  refine ⟨mem_read.mpr ⟨c,p,i.trans subset_union_right,a,b,linked_meets d,e,?_⟩,i⟩
  refine ⟨_,r,s,w,m,r.trans (subset_insert _ _),_,g.chart,?_,?_⟩
  · rw [funext g.action]
  rw [funext g.action,t]


structure Tip (D : List Pt) (m f : ℕ) : Prop where
  price : BranchCredit basePair.toFinset D.toFinset true 3
  hooks : Hooks 0 basePair.toFinset D.toFinset
  gift : Yield (basePair.toFinset ∪ D.toFinset) D.toFinset m f

theorem plain (b : BranchCredit basePair.toFinset D.toFinset true 3)
    (h : Hooks 0 basePair.toFinset D.toFinset)
    (z : Buds (basePair++D) D.toFinset 6 C) : Tip D 2 6 := by
  refine ⟨b,h,?_⟩
  simpa only [List.toFinset_append] using z.all

theorem nested (b : BranchCredit basePair.toFinset D.toFinset true 3)
    (h : Hooks 0 basePair.toFinset D.toFinset)
    (v : Spot m D E p w g) : Tip D m 1 := ⟨b,h,one v⟩

structure Twin (D : List Pt) : Prop where
  basic : Wren.Stem D
  tip : Yield (basePair.toFinset ∪ D.toFinset) D.toFinset 24 1

theorem doubled (b : Wren.Stem D) (q : Spot 24 D E p w g) : Twin D := ⟨b,one q⟩

end Grow.Saddle.Gauge.Cliff
end Hex.Honey
