import TideLimit
import ShoreMove

/-! A connected set with a closed boundary is a whole component. This permits certificates using just one flood per nontrivial directed contact. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

theorem flood (h : x ∈ U) (d : U ⊆ A) (e : Meets U)
    (g : ∀ p ∈ U, ∀ q ∈ A, Adj p q → q ∈ U) : component A x=U := by
  ext y
  rw [in_component]
  constructor
  · rintro ⟨_,t⟩
    exact t (· ∈ U) (fun p _ q n b m => g p m q n b) h
  intro m
  exact ⟨d m,fun P s => fun u => e P (fun p v q w => s p (d v) q (d w)) _ h u y m⟩

theorem flooded (h : x ∈ A) :
    x ∈ component A x ∧ component A x ⊆ A ∧ Meets (component A x) ∧
    ∀ p ∈ component A x, ∀ q ∈ A, Adj p q → q ∈ component A x := by
  refine ⟨component_non h,filter_subset ..,component_link A x,?_⟩
  intro p u q w v
  obtain ⟨l,e⟩ := in_component.mp u
  exact in_component.mpr ⟨w,e.trans (adj_linked l w v)⟩

structure Dock (A B : Finset Pt) (o : Pt) : Prop where
  left : o ∈ A
  right : o ∈ B
  overlap : ∀ x ∈ A, x ∈ B → x=o
  edge : ∀ x ∈ A, ∀ y ∈ B, Adj x y → x=o ∨ y=o
  first : Meets A
  second : Meets B

theorem Dock.swap (c : Dock A B o) : Dock B A o :=
  ⟨c.right,c.left,fun x u v => c.overlap x v u,
   fun x u y v e => (c.edge y v x u e.symm).symm,c.second,c.first⟩

theorem merged (a : Meets A) (b : Meets B) (h : o ∈ A) (g : o ∈ B) : Meets (A ∪ B) := by
  intro P s x m r y n
  have u := a P (fun p v q w => s p (mem_union_left _ v) q (mem_union_left _ w))
  have v := b P (fun p t q w => s p (mem_union_right _ t) q (mem_union_right _ w))
  have e := (mem_union.mp m).elim (fun l => u x l r o h) (fun l => v x l r o g)
  exact (mem_union.mp n).elim (u o h e y) (v o g e y)

theorem Dock.stay (c : Dock A B o) (m : x ∈ A) (u : x≠p)
    (v : o ∉ component (A.erase p) x) :
    component ((A ∪ B).erase p) x=component (A.erase p) x := by
  obtain ⟨f,g,h,l⟩ := flooded (mem_erase.mpr ⟨u,m⟩)
  refine flood f (g.trans (erase_subset_erase _ subset_union_left)) h ?_
  intro y n z b d
  obtain ⟨ne,w⟩ := mem_erase.mp b
  rcases mem_union.mp w with w|w
  · exact l y n z (mem_erase.mpr ⟨ne,w⟩) d
  have e : y≠o := fun e => v (e ▸ n)
  have r := (c.edge y (mem_erase.mp (g n)).2 z w d).resolve_left e
  exact l y n z (mem_erase.mpr ⟨ne,r.symm ▸ c.left⟩) d

end Harbors

end Hex.Honey
