import TrioList
import TrioRoute

/-! Each accepted opening pattern carries its exact size and a certified representative list. -/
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
variable {v : Seats} {G : List Pose} {H : Stock}

structure Item where
  atSite : Seats
  data : Stock
  count : ℕ

variable {I : Item} {J : List Item}

structure Good (a n : ℕ) (D : List Pt) (H : Stock) (I : Item) : Prop where
  holds : ∀ E ∈ I.data, OfTree a E.toFinset
  marks : ∀ E ∈ I.data, ∃ X Y Z, Marked n E.toFinset D I.atSite X Y Z
  distinct : I.data.Pairwise Distinct
  covers : Gallery H I.data D I.atSite
  size : I.data.length=I.count

theorem Legal.record (a : Legal k n D (s,t,u) L M N)
    (p : AllTurns D G) (q : Free3 n G (s,t,u))
    (g : Screens L M N)
    (l : Accepts D s H L) (m : Accepts D t add6 M) (r : Accepts D u add6 N)
    (w : score L M N=e) : Good k n D H ⟨(s,t,u),plots D L M N,e⟩ := by
  refine ⟨?_,?_,a.simple p q,g.cover l m r,amount.trans w⟩
  · intro E i
    obtain ⟨x,h,y,j,z,k,b,rfl⟩ := plots_mem i
    exact (a.showPlot _ h _ j _ k b).1
  intro E i
  obtain ⟨x,h,y,j,z,k,b,rfl⟩ := plots_mem i
  exact ⟨_,_,_,(a.showPlot _ h _ j _ k b).2⟩

theorem empty (h : Gallery H [] D v) : Good k n D H ⟨v,[],0⟩ :=
  ⟨by simp,by simp,by simp,h,rfl⟩

theorem deadL (d : Accepts D s H []) : Gallery H [] D (s,t,u) := by
  intro X i c
  obtain ⟨_,f,_⟩ := d _ i c
  contradiction

theorem deadM (d : Accepts D t add6 []) : Gallery H [] D (s,t,u) := by
  intro _ _ _ Y j c
  obtain ⟨_,f,_⟩ := d _ j c
  contradiction

theorem deadR (d : Accepts D u add6 []) : Gallery H [] D (s,t,u) := by
  intro _ _ _ _ _ _ Z j c
  obtain ⟨_,f,_⟩ := d _ j c
  contradiction

theorem Good.apart (a : ∀ w ∈ J, Good k n D H w) (m : AllTurns D G)
    (r : (J.map Item.atSite).Pairwise (Different3 n G)) : (J.flatMap Item.data).Pairwise Distinct := by
  refine List.pairwise_flatMap.mpr ⟨fun p i => (a p i).distinct,?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp r)
  intro p q i j f E l J h z
  obtain ⟨g,b⟩ := Congruent.pose_iff.mp z
  obtain ⟨_,_,_,c⟩ := (a p i).marks E l
  obtain ⟨_,_,_,v⟩ := (a q j).marks J h
  obtain ⟨u,w⟩ := c.matching v b
  exact f _ (m _ u) w

theorem Good.gallery (a : ∀ w ∈ J, Good k n D H w) (h : v ∈ J.map Item.atSite) :
    Gallery H (J.flatMap Item.data) D v := by
  obtain ⟨p,i,rfl⟩ := List.mem_map.mp h
  exact (a p i).covers.mono fun _ u => List.mem_flatMap.mpr ⟨p,i,u⟩

end Grow.Saddle.Gauge.Trio
end Hex.Honey
