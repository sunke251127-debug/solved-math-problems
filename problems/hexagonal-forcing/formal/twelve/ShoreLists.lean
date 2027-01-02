import ShoreJoint
import TailsP8

/-! Both the direct and the state-dependent inequalities can be used to certify a recovered pair. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

open Shores Books

structure Tray6 (D : List Pt) (s : Seat) (L : List Panel) : Prop where
  posts : Posts D s
  board : Board D s 4 31 L
  prints : Lines s L
  keys : Keys L
  screen : Accepts D s addP8 L

theorem pair6 (c : Central D.toFinset (cap s) (cap t) (tint s.2) (tint t.2) 2)
    (w : D.toFinset.card=22)
    (l : Tray6 D s L) (r : Tray6 D t M)
    (q : Charted b L M n k) (v : MotionRule D s t L M b g) :
    Checked (OfTree 6) 33 33 D addP8 addP8
      ⟨(s,t),layouts b D L M,tally n k g⟩ := by
  refine Grid.checked ⟨l.keys,r.keys,v,?_⟩ l.screen r.screen q
  intro x i y j h
  have ab := apart_of_clear (l.board.basic _ i).1 (r.board.basic _ j).1 h
  have ok := c.fork (l.board.fit _ i) (r.board.fit _ j)
    (l.board.far i) (r.board.far j) ab (by decide)
    (by rw [w,l.board.len i,r.board.len j,formula];decide)
  rw [List.toFinset_append,List.toFinset_append]
  exact attach (n:=31) (.inl ⟨rfl,rfl⟩) ok l.posts r.posts c.lsub c.rsub c.separate
    (l.prints _ i) (r.prints _ j) (l.board.far i) (r.board.far j) ab
    (l.board.fit _ i).flat (r.board.fit _ j).flat (l.board.free i) (r.board.free j)
    (l.board.len i) (r.board.len j)

structure Tray30 (D : List Pt) (s : Seat) (L : List Panel) : Prop where
  posts : Posts D s
  board : DeepBoard D s 4 35 L
  prints : Lines s L
  keys : Keys L
  screen : Accepts D s addW L

theorem pair30 (c : Credit D.toFinset (cap s) (cap t) (tint s.2) (tint t.2) 2)
    (w : D.toFinset.card=14)
    (l : Tray30 D s L) (r : Tray30 D t M)
    (q : Charted b L M n k) (v : MotionRule D s t L M b g) :
    Checked (OfTree 30) 37 37 D addW addW
      ⟨(s,t),layouts b D L M,tally n k g⟩ := by
  refine Grid.checked ⟨l.keys,r.keys,v,?_⟩ l.screen r.screen q
  intro x i y j h
  have ab := apart_of_clear (l.board.basic _ i).1 (r.board.basic _ j).1 h
  have ok := c.fork (l.board.fit _ i) (r.board.fit _ j)
    (l.board.far i) (r.board.far j) ab (by decide)
    (by rw [w,l.board.len i,r.board.len j,formula];decide)
  rw [List.toFinset_append,List.toFinset_append]
  exact attach (n:=35) (.inr ⟨rfl,rfl⟩) ok l.posts r.posts c.lsub c.rsub c.separate
    (l.prints _ i) (r.prints _ j) (l.board.far i) (r.board.far j) ab
    (l.board.fit _ i).flat (r.board.fit _ j).flat (l.board.free i) (r.board.free j)
    (l.board.len i) (r.board.len j)

end Grow.Saddle.Gauge

end Hex.Honey
