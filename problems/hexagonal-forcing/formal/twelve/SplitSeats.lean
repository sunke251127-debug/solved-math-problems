import Badge
import Ranks12

/-! Any isometry of two completed layouts induces a matching of the occupied sockets of the centre. -/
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


def cap (s : Seat) := (Seat.cap s).toFinset

def Pairs (g : Pose) (s t u v : Seat) :=
  (Touching ((cap s).image g.map) (cap u) ∧ Touching ((cap t).image g.map) (cap v)) ∨
  (Touching ((cap s).image g.map) (cap v) ∧ Touching ((cap t).image g.map) (cap u))

def MarkedAt (A : Finset Pt) (D : List Pt) (s t : Seat) :=
  ∃ X Y, Badge A D.toFinset (cap s) (cap t) X Y

theorem MarkedAt.rigid (a : MarkedAt A D s t) (d : MarkedAt B E u v)
    (w : B=A.image g.map) : E.toFinset=D.toFinset.image g.map ∧ Pairs g s t u v := by
  obtain ⟨X,Y,i⟩ := a
  obtain ⟨U,V,j⟩ := d
  exact ⟨i.reroot j w,j.pair (i.carry j w)⟩

structure Center (D : List Pt) (s t : Seat) : Prop where
  base : Optimal D.toFinset 4
  rate : Credit D.toFinset (cap s) (cap t) (tint s.2) (tint t.2) 4
  first : SolidOn D.toFinset (cap s)
  second : SolidOn D.toFinset (cap t)

theorem Center.draw (a : Center D s t) (l : Shelf D s L) (j : Shelf D t M)
    (i : x ∈ L) (m : y ∈ M) (v : clearPair x y=true) :
    Badge (D++x.cells++y.cells).toFinset D.toFinset (cap s) (cap t)
      x.cells.toFinset y.cells.toFinset := by
  have h := apart_of_clear (l.board.basic _ i).1 (j.board.basic _ m).1 v
  rw [List.toFinset_append,List.toFinset_append]
  exact ⟨a.rate.anchor8 (l.board.fit _ i) (j.board.fit _ m) (l.board.far i)
      (j.board.far m) h a.first a.second a.base (l.board.len i) (j.board.len m),
    rfl,side_of_pair rfl h (l.board.free i) (l.board.far i) (l.board.len i),
    side_of_pair (union_right_comm _ _ _) h.symm (j.board.free m) (j.board.far m) (j.board.len m),
    a.rate.separate.disj,h.disj⟩

theorem Center.marks (a : Center D s t) (l : Shelf D s L) (j : Shelf D t M)
    (i : E ∈ layouts b D L M) : MarkedAt E.toFinset D s t := by
  obtain ⟨x,u,y,v,_,f,rfl⟩ := in_layout.mp i
  exact ⟨_,_,a.draw l j u v f⟩

end Saddle
end Grow
end Hex.Honey
