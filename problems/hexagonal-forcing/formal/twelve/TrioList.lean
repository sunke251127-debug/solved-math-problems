import TrioSeal
import StarPairs

/-! The local list of ordered compatible triples. Its length can be computed without expanding a single 84-cell list. -/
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
variable {C : List Pt} {v : Seats} {G : List Pose} {H : Stock}

def allowed (x y z : Panel) := clearPair x y && clearPair x z && clearPair y z

def triples (L M N : List Panel) :=
  L.flatMap fun x => M.flatMap fun y => (N.filter (allowed x y)).map (fun z => (x,y,z))

def draw (D : List Pt) (w : Panel × Panel × Panel) :=
  D++w.1.cells++w.2.1.cells++w.2.2.cells

def plots (D : List Pt) (L M N : List Panel) := (triples L M N).map (draw D)

def score (L M N : List Panel) :=
  (L.map fun x => (M.map fun y => (N.filter (allowed x y)).length).sum).sum

theorem amount : (plots D L M N).length=score L M N := by
  simp [plots,triples,score,List.length_flatMap]

theorem mem_triples : (x,y,z) ∈ triples L M N ↔
    x ∈ L ∧ y ∈ M ∧ z ∈ N ∧ allowed x y z=true := by
  simp only [triples,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨x,i,y,j,z,⟨k,h⟩,rfl,rfl,rfl⟩
    exact ⟨i,j,k,h⟩
  rintro ⟨i,j,k,h⟩
  exact ⟨x,i,y,j,z,⟨k,h⟩,rfl,rfl,rfl⟩

theorem plots_mem (h : C ∈ plots D L M N) :
    ∃ x ∈ L, ∃ y ∈ M, ∃ z ∈ N, allowed x y z=true ∧ C=draw D (x,y,z) := by
  obtain ⟨⟨x,y,z⟩,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,j,k,e⟩ := mem_triples.mp m
  exact ⟨x,i,y,j,z,k,e,rfl⟩

structure Screens (L M N : List Panel) : Prop where
  xy : Desk12.ExactPair L M
  xz : Desk12.ExactPair L N
  yz : Desk12.ExactPair M N

theorem Screens.cover (a : Screens L M N) (l : Accepts D s H L)
    (m : Accepts D t add6 M) (r : Accepts D u add6 N) :
    Gallery H (plots D L M N) D (s,t,u) := by
  intro X i f Y j g Z k h ab ac bc
  obtain ⟨x,i,e⟩ := l _ i f
  obtain ⟨y,j,b⟩ := m _ j g
  obtain ⟨z,k,c⟩ := r _ k h
  have q : allowed x y z=true := by
    have l := a.xy _ i _ j (by rw [e,b];exact ab)
    have m := a.xz _ i _ k (by rw [e,c];exact ac)
    have r := a.yz _ j _ k (by rw [b,c];exact bc)
    simp [allowed,l,m,r]
  refine ⟨_,List.mem_map.mpr ⟨(x,y,z),mem_triples.mpr ⟨i,j,k,q⟩,rfl⟩,?_⟩
  simp only [draw,List.toFinset_append,e,b,c]
  exact Congruent.refl _

structure Legal (a n : ℕ) (D : List Pt) (v : Seats) (L M N : List Panel) : Prop where
  left : Keys L
  middle : Keys M
  right : Keys N
  valid : ValidSeats v
  showPlot : ∀ x ∈ L, ∀ y ∈ M, ∀ z ∈ N, allowed x y z=true →
    OfTree a (draw D (x,y,z)).toFinset ∧ Marked n (draw D (x,y,z)).toFinset D v
      x.cells.toFinset y.cells.toFinset z.cells.toFinset

theorem Legal.unique (a : Legal k n D v L M N) (m : AllTurns D G) (q : Free3 n G v)
    {r t u : Panel} (i : x ∈ L) (j : y ∈ M) (l : z ∈ N)
    (ir : r ∈ L) (jt : t ∈ M) (lu : u ∈ N)
    (f : allowed x y z=true) (g : allowed r t u=true)
    (h : Congruent (draw D (x,y,z)).toFinset (draw D (r,t,u)).toFinset) :
    x.ix=r.ix ∧ y.ix=t.ix ∧ z.ix=u.ix := by
  obtain ⟨b,c,d⟩ := (a.showPlot _ i _ j _ l f).2.rigid
    (a.showPlot _ ir _ jt _ lu g).2 h m q a.valid
  exact ⟨a.left.number i ir b,a.middle.number j jt c,a.right.number l lu d⟩

theorem Legal.simple (a : Legal k n D v L M N) (m : AllTurns D G) (q : Free3 n G v) :
    (plots D L M N).Pairwise Distinct := by
  unfold plots triples
  rw [List.pairwise_map,List.pairwise_flatMap]
  constructor
  · intro x i
    rw [List.pairwise_flatMap]
    constructor
    · intro y j
      rw [List.pairwise_map,List.pairwise_filter]
      refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp a.right.positions)
      intro z w k l ne f g h
      exact ne (a.unique m q i j k i j l f g h).2.2
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp a.middle.positions)
    intro y t j l ne A r B s
    obtain ⟨z,p,rfl⟩ := List.mem_map.mp r
    obtain ⟨w,u,rfl⟩ := List.mem_map.mp s
    obtain ⟨k,f⟩ := List.mem_filter.mp p
    obtain ⟨o,g⟩ := List.mem_filter.mp u
    exact fun h => ne (a.unique m q i j k i l o f g h).2.1
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp a.left.positions)
  intro x r i l ne A p B s
  obtain ⟨y,j,e⟩ := List.mem_flatMap.mp p
  obtain ⟨t,u,w⟩ := List.mem_flatMap.mp s
  obtain ⟨z,h,rfl⟩ := List.mem_map.mp e
  obtain ⟨b,c,rfl⟩ := List.mem_map.mp w
  obtain ⟨k,f⟩ := List.mem_filter.mp h
  obtain ⟨o,g⟩ := List.mem_filter.mp c
  exact fun e => ne (a.unique m q i j k l u o f g e).1

end Grow.Saddle.Gauge.Trio
end Hex.Honey
