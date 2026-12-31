import Sheet
import TileTurns
import TintAxis

/-! On the diagonal the swap acts on the completed shape. Off the diagonal every stabilizing motion fixes the whole lattice. -/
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


def diagonal (b : Bool) (x y : Panel) := b && (x.ix == y.ix)

theorem Exchange.restore (w : Exchange D s t L M g) (l : Shelf D s L) (r : Shelf D t M)
    (u : x ∈ L) (v : y ∈ M) (e : x.ix=y.ix) :
    (D++x.cells++y.cells).toFinset=(D++x.cells++y.cells).toFinset.image g.map := by
  obtain ⟨z,m,f,p⟩ := w.left x u
  obtain ⟨q,n,h,a⟩ := w.right y v
  have i := identify r.positions m v (f.symm.trans e)
  have j := identify l.positions n u (h.symm.trans e.symm)
  subst z q
  have c := same_iff.mp w.centre
  have t := same_iff.mp p
  have d := same_iff.mp a
  rw [map_list] at c t d
  rw [List.toFinset_append,List.toFinset_append,image_union,image_union,c,t,d,union_right_comm]

def MotionRule (D : List Pt) (s t : Seat) (L M : List Panel) (b : Bool) (h : Pose) :=
  UniqueTurns D s t b h ∧ (b=true → Exchange D s t L M h)

theorem MotionRule.fixed (w : MotionRule D s t L M b h)
    (a : Center D s t) (l : Shelf D s L) (d : Shelf D t M)
    (u : x ∈ L) (v : y ∈ M) (c : clearPair x y=true)
    (f : (D++x.cells++y.cells).toFinset=(D++x.cells++y.cells).toFinset.image g.map) :
    g.map=id ∨ (diagonal b x y=true ∧ g=h) := by
  have m := a.draw l d u v c
  rcases w.1 g (m.reroot m f) (m.pair (m.carry m f)) with eq|⟨r,rfl⟩
  · exact .inl eq
  have eq := (cross_badge m m f (w.2 r) l d u v u v).1
  exact .inr ⟨by simp [diagonal,r,eq],rfl⟩

theorem MotionRule.satisfies (w : MotionRule D s t L M b h)
    (a : Center D s t) (l : Shelf D s L) (d : Shelf D t M)
    (u : x ∈ L) (v : y ∈ M) (c : clearPair x y=true)
    (P : Pose → Bool) (off : ∀ g : Pose, g.map=id → P g=false) :
    (∃ g : Pose, P g=true ∧
      (D++x.cells++y.cells).toFinset=(D++x.cells++y.cells).toFinset.image g.map) ↔
    diagonal b x y=true ∧ P h=true := by
  constructor
  · rintro ⟨g,e,f⟩
    rcases w.fixed a l d u v c f with t|⟨r,rfl⟩
    · exact (Bool.false_ne_true ((off g t).symm.trans e)).elim
    exact ⟨r,e⟩
  rintro ⟨t,k⟩
  obtain ⟨m,n⟩ := Bool.and_eq_true_iff.mp t
  exact ⟨_,k,(w.2 m).restore l d u v (eq_of_beq n)⟩

end Saddle
end Grow
end Hex.Honey
