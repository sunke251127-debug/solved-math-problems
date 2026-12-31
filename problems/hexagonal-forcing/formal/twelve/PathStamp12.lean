import PathBadge12

/-! Within an ordered seat pair all lattice freedom has been removed. Distinct pairs are checked against the entire stabilizer of the centre. -/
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

variable {W F C G H : Finset Pt} {a e : Seat × Seat} {P : List Pose}
  {I J' : List (Seat × Seat)} {V₁ V₂ : Stock}


def PathTest (P : List Pose) (a : Seat × Seat) :=
  ∀ g ∈ P, Links2 g a a → g=identity

def PathSplit (P : List Pose) (a e : Seat × Seat) :=
  ∀ g ∈ P, ¬Links2 g a e

def PathTag (A : Finset Pt) (D : List Pt) (a : Seat × Seat) :=
  ∃ X Y, PathMark A D a X Y

theorem PathTag.anchor (z : PathTag A D a) : PathAnchor A D.toFinset := by
  obtain ⟨_,_,v⟩ := z
  exact v.anchor

theorem PathTag.apart (z : PathTag A D a) (q : PathTag B D e) (h : AllTurns D P)
    (w : PathSplit P a e) : ¬Congruent A B := by
  obtain ⟨_,_,i⟩ := z
  obtain ⟨_,_,j⟩ := q
  intro l
  obtain ⟨g,u⟩ := Congruent.pose_iff.mp l
  obtain ⟨d,f⟩ := PathBadge.link i j u
  exact w _ (h _ d) f

theorem PathBadge.fixed (z : PathMark A D a X Y) (q : PathMark B D a U V)
    (h : AllTurns D P) (w : PathTest P a) (v : Congruent A B) : X=U ∧ Y=V := by
  obtain ⟨g,b⟩ := Congruent.pose_iff.mp v
  obtain ⟨m,l⟩ := PathBadge.link z q b
  have r := w _ (h _ m) l
  subst g
  rw [show identity.map=id from funext fun _ => zero_add _,image_id] at b
  subst B
  exact z.equal q

structure PathCore (D : List Pt) (a : Seat × Seat) : Prop where
  base : Optimal D.toFinset 3
  cost : Credit D.toFinset (cap a.1) (cap a.2) (tint a.1.2) (tint a.2.2) 3
  left : SolidOn D.toFinset (cap a.1)
  right : SolidOn D.toFinset (cap a.2)
  west : SafePort D.toFinset (cap a.1)
  east : SafePort D.toFinset (cap a.2)

theorem PathCore.draw (c : PathCore D a) (u : Shelf D a.1 L) (v : DeepBoard D a.2 5 44 M)
    (i : x ∈ L) (j : y ∈ M) (h : clearPair x y=true) :
    PathMark (D++x.cells++y.cells).toFinset D a x.cells.toFinset y.cells.toFinset := by
  have p := u.board
  have g := apart_of_clear (p.basic _ i).1 (v.basic _ j).1 h
  rw [List.toFinset_append,List.toFinset_append]
  exact ⟨c.cost.path_anchor (p.fit _ i) (v.fit _ j) (p.far i) (v.far j) g c.west c.east
      c.left c.right c.base (p.len i) (v.len j),rfl,
    petal rfl g (p.free i) (p.far i) (p.len i) (by decide),
    petal (union_right_comm ..) g.symm (v.free j) (v.far j) (v.len j) (by decide),
    c.cost.separate,c.east.tight⟩

end Saddle
end Grow
end Hex.Honey
