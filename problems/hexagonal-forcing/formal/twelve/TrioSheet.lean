import TrioEntry

/-! Combine the lists for different centres. The centre can be recovered from every accepted shape, so different centre orbits do not interact. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Trio
open Shores Books
variable {A B X Y Z S T U : Finset Pt} {a b c e k l m n : ℕ} {p q r : Pt}
  {s t u : Seat} {D E : List Pt} {L M N : List Panel} {x y z : Panel}
  {g : Pose} {f : Bool} {F : Chart f}
variable {J : List Item} {G : List Pose} {H : Stock}

structure Folder where
  tile : List Pt
  data : Stock
  count : ℕ

def folder (D : List Pt) (J : List Item) : Folder :=
  ⟨D,J.flatMap Item.data,(J.map Item.count).sum⟩

structure Complete (a n : ℕ) (R : Folder) : Prop where
  holds : ∀ E ∈ R.data, OfTree a E.toFinset
  marks : ∀ E ∈ R.data, ∃ v X Y Z, Marked n E.toFinset R.tile v X Y Z
  distinct : R.data.Pairwise Distinct
  size : R.data.length=R.count

theorem organize (a : ∀ w ∈ J, Good k n D H w) (m : AllTurns D G)
    (r : (J.map Item.atSite).Pairwise (Different3 n G)) :
    Complete k n (folder D J) := by
  refine ⟨?_,?_,Good.apart a m r,?_⟩
  · intro E h
    obtain ⟨p,i,b⟩ := List.mem_flatMap.mp h
    exact (a p i).holds E b
  · intro E h
    obtain ⟨p,i,b⟩ := List.mem_flatMap.mp h
    exact ⟨_,(a p i).marks E b⟩
  change (J.flatMap Item.data).length=(J.map Item.count).sum
  rw [List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun p i => (a p i).size)

variable {R V : Folder} {Q : List Folder}

theorem Complete.core (a : Complete k n R) (b : Complete k n V)
    (x : D ∈ R.data) (y : E ∈ V.data) (c : Congruent D.toFinset E.toFinset) :
    Congruent R.tile.toFinset V.tile.toFinset := by
  obtain ⟨g,h⟩ := Congruent.pose_iff.mp c
  obtain ⟨_,_,_,_,u⟩ := a.marks D x
  obtain ⟨_,_,_,_,v⟩ := b.marks E y
  exact Congruent.pose_iff.mpr ⟨_,(u.matching v h).1⟩

theorem finish (a : ∀ r ∈ Q, Complete k n r) (p : (Q.map Folder.tile).Pairwise Distinct)
    (e : (Q.map Folder.count).sum=l)
    (z : ∀ A, OfTree k A → Within (Q.flatMap Folder.data) A) :
    Roster (OfTree k) (Q.flatMap Folder.data) ∧ CountsClasses (OfTree k) l := by
  have g : Roster (OfTree k) (Q.flatMap Folder.data) := by
    refine ⟨?_,?_,z⟩
    · intro E h
      obtain ⟨r,i,b⟩ := List.mem_flatMap.mp h
      exact (a r i).holds E b
    refine List.pairwise_flatMap.mpr ⟨fun r i => (a r i).distinct,?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp p)
    intro x y i j f E t J h u
    exact f ((a x i).core (a y j) t h u)
  refine ⟨g,g.number stable_tree ?_⟩
  rw [List.length_flatMap,← e]
  exact congrArg List.sum (List.map_congr_left fun p i => (a p i).size)

theorem simple_tiles (p : ((Q.map Folder.tile).map mark2).Nodup) :
    (Q.map Folder.tile).Pairwise Distinct :=
  List.Pairwise.imp (fun ne c => ne c.invariant) (List.pairwise_map.mp p)

end Grow.Saddle.Gauge.Trio
end Hex.Honey
