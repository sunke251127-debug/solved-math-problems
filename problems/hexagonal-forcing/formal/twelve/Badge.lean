import CompareSides

/-! The two possible matches for marked ports of a central tile. The marks need not have been given with the input shape. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}


structure Badge (A B S T X Y : Finset Pt) : Prop where
  anchor : Anchor8 A B
  cover : A=B ∪ X ∪ Y
  left : Side A B S X
  right : Side A B T Y
  split : Disjoint S T
  free : Disjoint X Y

variable {C D : Finset Pt}

theorem Badge.flip (z : Badge A B S T X Y) : Badge A B T S Y X :=
  ⟨z.anchor,z.cover.trans (union_right_comm _ _ _),z.right,z.left,z.split.symm,z.free.symm⟩

theorem Badge.match_left (z : Badge A B S T X Y)
    (a : Side A B R U) (m : ¬ Touching R T) : U=X := by
  apply eq_of_subset_of_card_le _ (by rw [a.size,z.left.size])
  intro p i
  have s := a.sub i
  rw [z.cover] at s
  have f : p ∉ Y := fun j => m (a.hits z.right z.anchor.1 ⟨p,i,j⟩)
  exact (mem_union.mp ((mem_union.mp s).resolve_right f)).resolve_left (disjoint_right.mp a.clear i)

theorem Badge.pair (z : Badge A B S T X Y) (a : Badge A B R K U V) :
    (Touching R S ∧ Touching K T) ∨ (Touching R T ∧ Touching K S) := by
  have eq1 {R K U V C D X Y : Finset Pt} (x : Badge A B C D X Y) (y : Badge A B R K U V) (e : U=X) : V=Y := by
    apply eq_of_subset_of_card_le _ (by rw [y.right.size,x.right.size])
    intro p i
    have w := y.right.sub i
    rw [x.cover,← e] at w
    exact (mem_union.mp w).resolve_left fun j => (mem_union.mp j).elim
      (disjoint_right.mp y.right.clear i) (disjoint_right.mp y.free i)
  have both {R U C X : Finset Pt} (u : Side A B R U) (v : Side A B C X) (e : U=X) : Touching R C := by
    obtain ⟨p,i⟩ := card_pos.mp (show 0<U.card by rw [u.size];decide)
    exact u.hits v z.anchor.1 ⟨p,i,e ▸ i⟩
  by_cases d : Touching R S
  · by_cases l : Touching K T
    · exact .inl ⟨d,l⟩
    have h := z.match_left a.right l
    have e := eq1 z a.flip h
    exact .inr ⟨both a.left z.right e,both a.right z.left h⟩
  have h := z.flip.match_left a.left d
  have e := eq1 z.flip a h
  exact .inr ⟨both a.left z.right h,both a.right z.left e⟩

theorem Badge.reroot (z : Badge A B S T X Y) (a : Badge C D R K U V)
    (e : C=A.image g.map) : D=B.image g.map := by
  rw [← funext g.action] at e ⊢
  exact z.anchor.move a.anchor e

theorem Badge.carry (z : Badge A B S T X Y) (a : Badge C D R K U V)
    (e : C=A.image g.map) :
    Badge C D (S.image g.map) (T.image g.map) (X.image g.map) (Y.image g.map) := by
  have d := z.reroot a e
  have dis {L M : Finset Pt} (w : Disjoint L M) : Disjoint (L.image g.map) (M.image g.map) := by
    apply disjoint_left.mpr
    intro p h k
    obtain ⟨x,m,rfl⟩ := mem_image.mp h
    obtain ⟨y,n,r⟩ := mem_image.mp k
    rw [← g.action,← g.action] at r
    exact disjoint_left.mp w m (g.chart.inj r ▸ n)
  refine ⟨a.anchor,?_,?_,?_,dis z.split,dis z.free⟩
  · rw [d,e,z.cover,image_union,image_union]
  · rw [d,e]; exact z.left.map g
  rw [d,e]; exact z.right.map g

end Saddle
end Grow
end Hex.Honey
