import ThreeShelf
import Sheet

/-! Build precisely the list of compatible triples. The geometric argument proves that this list has no pair of congruent rows. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}

variable {W F C G H : Finset Pt} {a e : Trio} {I J' : List Trio} {P : List Pose}


def duoAt (D : List Pt) (M N : List Panel) (x : Panel) : Stock :=
  M.flatMap fun y => (N.filter (ok3 x y)).map (join3 D x y)

def layouts3 (D : List Pt) (L M N : List Panel) := L.flatMap (duoAt D M N)

def rows3 (L M N : List Panel) :=
  (L.map fun x => (M.map fun y => (N.filter (ok3 x y)).length).sum).sum

theorem length3 (D : List Pt) (L M N : List Panel) :
    (layouts3 D L M N).length=rows3 L M N := by
  simp [layouts3,duoAt,rows3,List.length_flatMap]

theorem mem_duo : E ∈ duoAt D M N x ↔
    ∃ y ∈ M, ∃ z ∈ N, ok3 x y z=true ∧ join3 D x y z=E := by
  simp only [duoAt,List.mem_flatMap,List.mem_map,List.mem_filter,and_assoc]

theorem mem_three : E ∈ layouts3 D L M N ↔
    ∃ x ∈ L, ∃ y ∈ M, ∃ z ∈ N, ok3 x y z=true ∧ join3 D x y z=E := by
  simp only [layouts3,List.mem_flatMap,mem_duo]

theorem ThreeSheet.marked (a' : ThreeSheet D a L M N) (i : E ∈ layouts3 D L M N) :
    Tagged E.toFinset D a := by
  obtain ⟨x,l,y,j,z,k,t,rfl⟩ := mem_three.mp i
  exact ⟨_,_,_,a'.draw l j k t⟩

theorem ThreeSheet.separate (v : ThreeSheet D a L M N) (h : AllTurns D P) (w : TrioTest P a) :
    (layouts3 D L M N).Pairwise Distinct := by
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro x i
    refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
    · intro y j
      rw [List.pairwise_map,List.pairwise_filter]
      refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp v.third.positions)
      intro z r b c d f e p
      exact d (v.unique h w i j b f i j c e p).2.2
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp v.second.positions)
    intro y y' j j' ne A f B e
    obtain ⟨z,u,rfl⟩ := List.mem_map.mp f
    obtain ⟨z',u',rfl⟩ := List.mem_map.mp e
    obtain ⟨k,t⟩ := List.mem_filter.mp u
    obtain ⟨k',t'⟩ := List.mem_filter.mp u'
    exact fun r => ne (v.unique h w i j k t i j' k' t' r).2.1
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp v.first.positions)
  intro x x' i i' ne A f B e
  obtain ⟨y,j,z,k,t,rfl⟩ := mem_duo.mp f
  obtain ⟨y',j',z',k',t',rfl⟩ := mem_duo.mp e
  exact fun r => ne (v.unique h w i j k t i' j' k' t' r).1

end Saddle
end Grow
end Hex.Honey
