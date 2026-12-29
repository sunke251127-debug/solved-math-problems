import RoomMark
import NonaCount

/-! The central six-cell room survives each of the two gluing operations, with the exact original cells. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

variable {Z S T X Y : Finset Pt} {a b : ℕ}

theorem pivot_bears (p : SupportedPivot A Z true k) (l : 3≤k)
    (h : Optimal A k) (f : Z.card=6) : Bears A (inertia Z) := by
  obtain ⟨⟨P,M⟩,e,t⟩ := p.witness
  change P=areaOf A at e
  subst P
  let W : World := ⟨A,M,p.flat,t.perfect⟩
  obtain ⟨u,_,z⟩ := World.pivot_triple (D:=W) h l p.sub f t
  exact ⟨W,rfl,u,congrArg inertia z⟩

theorem pivot_record (p : SupportedPivot A Z true 1)
    (x : LockedArm S X true a) (y : LockedArm T Y true b) (s : S ⊆ Z) (t : T ⊆ Z)
    (u : Apart (A \ S) X) (v : Apart (A \ T) Y) (q : Apart X Y) (h : b+(a+1)=9)
    (n : Optimal (A ∪ X ∪ Y) 9) (f : Z.card=6) : Bears (A ∪ X ∪ Y) (inertia Z) := by
  have r : Apart ((A ∪ X) \ T) Y := by
    apply (v.symm.add q.symm).symm.sub
    intro i m
    obtain ⟨g,z⟩ := mem_sdiff.mp m
    exact mem_union.mpr ((mem_union.mp g).imp_left (fun e => mem_sdiff.mpr ⟨e,z⟩))
  have d := (p.add x s u).add y t r
  rw [h] at d
  exact pivot_bears d (by decide) n f

def Recognizes (m : ℤ) (L : Stock) := ∀ W ∈ L, Traced m W.toFinset

theorem traces {H Z : List Pt} {s t : Seat} {L R : List Panel} {n r : ℕ} {w : Bool}
    (g : CrownPin H Z s t) (l : PivotBoard H s a n L) (q : PivotBoard H t b r R)
    (h : b+(a+1)=9) (v : TripleStock 9 (layouts w H L R)) (d : mark2 Z=m) :
    Recognizes m (layouts w H L R) := by
  intro W z
  have u := (v W z).1.1
  refine ⟨u,?_⟩
  obtain ⟨x,i,y,j,_,c,rfl⟩ := in_layout.mp z
  have p := apart_of_clear (l.basic _ i).1 (q.basic _ j).1 c
  have e := l.fit _ i
  have f := q.fit _ j
  rw [g.sw] at e
  rw [g.se] at f
  rw [List.toFinset_append,List.toFinset_append] at u ⊢
  rw [← d]
  exact pivot_record g.center e f g.west g.east (l.far i) (q.far j) p h u g.size

end Grow.Rooms

end Hex.Honey
