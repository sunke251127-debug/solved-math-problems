import SplitSeats

/-! The stabilizer of a marked pair has either one or two elements. The second element reverses the panel numbers. -/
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


structure Exchange (D : List Pt) (s t : Seat) (L M : List Panel) (g : Pose) : Prop where
  centre : same (D.map g.map) D=true
  lr : (cap s).image g.map=cap t
  rl : (cap t).image g.map=cap s
  left : mirrorSide g L M
  right : mirrorSide g M L

def UniqueTurns (D : List Pt) (s t : Seat) (b : Bool) (h : Pose) :=
  ∀ g : Pose, D.toFinset=D.toFinset.image g.map → Pairs g s t s t →
    g.map=id ∨ (b=true ∧ g=h)

theorem Badge.left_eq (z : Badge A B S T X Y) (a : Badge A B S T U V) : X=U :=
  (z.match_left a.left (fun ⟨_,x,y⟩ => disjoint_left.mp z.split x y)).symm

theorem Badge.right_eq (z : Badge A B S T X Y) (a : Badge A B S T U V) : Y=V :=
  z.flip.left_eq a.flip

theorem same_badge (a : Badge A B (cap s) (cap t) X Y)
    (d : Badge U B (cap s) (cap t) S T) (eq : U=A.image g.map)
    (l : g.map=id) : X=S ∧ Y=T := by
  rw [l,image_id] at eq
  subst U
  exact ⟨a.left_eq d,a.right_eq d⟩

theorem cross_badge (a : Badge A D.toFinset (cap s) (cap t) x.cells.toFinset y.cells.toFinset)
    (d : Badge B D.toFinset (cap s) (cap t) z.cells.toFinset r.cells.toFinset)
    (eq : B=A.image g.map) (w : Exchange D s t L M g)
    (l : Shelf D s L) (m : Shelf D t M)
    (i : x ∈ L) (j : y ∈ M) (p : z ∈ L) (q : r ∈ M) :
    x.ix=r.ix ∧ y.ix=z.ix := by
  have f := a.carry d eq
  rw [w.lr,w.rl] at f
  exact ⟨m.transfer w.left i q (f.left_eq d.flip),l.transfer w.right j p (f.right_eq d.flip)⟩

end Saddle
end Grow
end Hex.Honey
