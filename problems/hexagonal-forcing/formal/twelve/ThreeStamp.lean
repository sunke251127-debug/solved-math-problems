import ThreeBadge

/-! Recover the individual branches in a fixed chart using the three disjoint sockets. -/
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

variable {W F C G H : Finset Pt} {a e : Trio} {I J' : List Trio} {P : List Pose}


theorem no_touch (p : Apart S T) : ¬Touching S T := by
  rintro ⟨x,i,j⟩
  exact p _ i _ j (.inl rfl)

theorem ThreeBadge.equal (z : ThreeBadge A B S T U W X Y)
    (q : ThreeBadge A B S T U F G H) (f : Apart S T) (t : Apart S U) (v : Apart T U) :
    W=F ∧ X=G ∧ Y=H := by
  have o := z.anchor.1
  exact ⟨eq_of_subset_of_card_le (z.first.include_one o q.cover q.second q.third
      (no_touch f) (no_touch t)) (by rw [z.first.size,q.first.size]),
    eq_of_subset_of_card_le (z.second.include_one o q.left q.first q.third
      (no_touch f.symm) (no_touch v)) (by rw [z.second.size,q.second.size]),
    eq_of_subset_of_card_le (z.third.include_one o q.right q.first q.second
      (no_touch t.symm) (no_touch v.symm)) (by rw [z.third.size,q.third.size])⟩

def TrioTest (P : List Pose) (a : Trio) :=
  ∀ g ∈ P, Links3 g a a → g=identity

def Split3 (P : List Pose) (a e : Trio) :=
  ∀ g ∈ P, ¬ Links3 g a e

def Tagged (A : Finset Pt) (D : List Pt) (a : Trio) := ∃ W X Y, TriMark A D a W X Y

theorem Tagged.anchor (w : Tagged A D a) : ForkAnchor A D.toFinset := by
  obtain ⟨_,_,_,t⟩ := w
  exact t.anchor

theorem Tagged.apart (z : Tagged A D a) (q : Tagged B D e) (s : AllTurns D P)
    (k : Split3 P a e) : ¬Congruent A B := by
  obtain ⟨W,X,Y,t⟩ := z
  obtain ⟨F,G,H,u⟩ := q
  intro h
  obtain ⟨g,w⟩ := Congruent.pose_iff.mp h
  obtain ⟨f,l⟩ := ThreeBadge.link t u w
  exact k _ (s _ f) l

theorem ThreeBadge.fixed (z : TriMark A D a W X Y) (q : TriMark B D a F G H)
    (s : AllTurns D P) (k : TrioTest P a) (v : Congruent A B) : B=A := by
  obtain ⟨g,w⟩ := Congruent.pose_iff.mp v
  obtain ⟨f,l⟩ := ThreeBadge.link z q w
  have h := k _ (s _ f) l
  subst g
  rw [w,show identity.map=id from funext fun _ => zero_add _,image_id]

end Saddle
end Grow
end Hex.Honey
