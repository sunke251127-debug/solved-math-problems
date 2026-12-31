import FourReady

/-! First pair the two closest sockets on each side, then check the four remaining pairs. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {x y z w : Panel} {L R : List Panel} {g : Pose} {s : Seat}


def sidePairs (L R : List Panel) :=
  L.flatMap fun a => (R.filter (clearPair a)).map (fun d => (a,d))

theorem mem_sidePairs : (x,y) ∈ sidePairs L R ↔ x ∈ L ∧ y ∈ R ∧ clearPair x y=true := by
  simp only [sidePairs,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨a,p,b,⟨q,r⟩,rfl,rfl⟩
    exact ⟨p,q,r⟩
  rintro ⟨p,q,r⟩
  exact ⟨x,p,y,⟨q,r⟩,rfl,rfl⟩

structure Quad12 where
  a : Panel
  b : Panel
  c : Panel
  d : Panel

def Quad12.draw (q : Quad12) := starList q.a.cells q.b.cells q.c.cells q.d.cells

structure Desk12 where
  a : List Panel
  b : List Panel
  c : List Panel
  d : List Panel

def fourChecks (x y : Panel × Panel) :=
  clearPair x.1 y.1 && clearPair x.1 y.2 && clearPair y.1 x.2 && clearPair y.2 x.2

def pairCross (L R : List (Panel × Panel)) :=
  L.flatMap fun x => (R.filter (fourChecks x)).map (fun y => Quad12.mk x.1 y.1 y.2 x.2)

namespace Desk12
variable {D : Desk12} {q : Quad12}

def candidates (D : Desk12) := pairCross (sidePairs D.a D.d) (sidePairs D.b D.c)

structure Located (D : Desk12) (q : Quad12) : Prop where
  a : q.a ∈ D.a
  b : q.b ∈ D.b
  c : q.c ∈ D.c
  d : q.d ∈ D.d
  apart : Clear4 q.a.cells q.b.cells q.c.cells q.d.cells

structure Approved (D : Desk12) : Prop where
  ax : ∀ x ∈ D.a, StarPanel postA x
  by' : ∀ y ∈ D.b, StarPanel postB y
  cz : ∀ z ∈ D.c, StarPanel postC z
  dw : ∀ w ∈ D.d, StarPanel south4 w

def ExactPair (L R : List Panel) : Prop :=
  ∀ x ∈ L, ∀ y ∈ R, Apart x.cells.toFinset y.cells.toFinset → clearPair x y=true

theorem certified_exact {K : List (List (ℕ × ℕ))} (p : certified L R K=true) :
    ExactPair L R := fun _ i _ j => clear_of_apart p i j

structure Exhaustive (D : Desk12) : Prop where
  ab : ExactPair D.a D.b
  ac : ExactPair D.a D.c
  ad : ExactPair D.a D.d
  bc : ExactPair D.b D.c
  bd : ExactPair D.b D.d
  cd : ExactPair D.c D.d

theorem Exhaustive.mem (h : D.Exhaustive) (f : D.Located q) :
    q ∈ D.candidates := by
  obtain ⟨a,b,c,d,v⟩ := f
  exact List.mem_flatMap.mpr ⟨(q.a,q.d),mem_sidePairs.mpr ⟨a,d,h.ad _ a _ d v.ad⟩,
    List.mem_map.mpr ⟨(q.b,q.c),List.mem_filter.mpr ⟨mem_sidePairs.mpr
      ⟨b,c,h.bc _ b _ c v.bc⟩,by
        simp only [fourChecks,h.ab _ a _ b v.ab,h.ac _ a _ c v.ac,
          h.bd _ b _ d v.bd,h.cd _ c _ d v.cd,Bool.and_self]⟩,rfl⟩⟩

theorem Approved.located (h : D.Approved) (f : q ∈ D.candidates) : D.Located q := by
  obtain ⟨⟨x,w⟩,p,t⟩ := List.mem_flatMap.mp f
  obtain ⟨⟨y,z⟩,u,rfl⟩ := List.mem_map.mp t
  obtain ⟨v,r⟩ := List.mem_filter.mp u
  obtain ⟨a,d,ad⟩ := mem_sidePairs.mp p
  obtain ⟨b,c,bc⟩ := mem_sidePairs.mp v
  simp only [fourChecks,Bool.and_eq_true] at r
  obtain ⟨⟨⟨ab,ac⟩,bd⟩,cd⟩ := r
  have X := (h.ax _ a).data.1
  have Y := (h.by' _ b).data.1
  have Z := (h.cz _ c).data.1
  have W := (h.dw _ d).data.1
  exact ⟨a,b,c,d,apart_of_clear X Y ab,apart_of_clear X Z ac,
    apart_of_clear X W ad,apart_of_clear Y Z bc,apart_of_clear Y W bd,apart_of_clear Z W cd⟩

end Desk12

end Hex.Honey.Grow
