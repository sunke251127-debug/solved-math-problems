import Petal
import ForkAnchor
import ForkFrame
import TileTurns

/-! The long branch needs space in a long branch or in both smaller branches of any second description. -/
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


structure ThreeBadge (A B S T U W X Y : Finset Pt) : Prop where
  anchor : ForkAnchor A B
  cover : A=B ∪ W ∪ X ∪ Y
  first : Petal A B S W 35
  second : Petal A B T X 22
  third : Petal A B U Y 22

theorem ThreeBadge.left (z : ThreeBadge A B S T U W X Y) : A=B ∪ X ∪ W ∪ Y := by
  rw [z.cover,union_right_comm B W X]

theorem ThreeBadge.right (z : ThreeBadge A B S T U W X Y) : A=B ∪ Y ∪ W ∪ X := by
  rw [z.cover,union_right_comm (B ∪ W) X Y,union_right_comm B W Y]

theorem ThreeBadge.long (z : ThreeBadge A B S T U W X Y) (a : Petal A B R V 35) :
    Touching R S ∨ (Touching R T ∧ Touching R U) := by
  by_cases p : Touching R S
  · exact .inl p
  refine .inr ⟨?_,?_⟩
  · by_contra l
    have k := card_le_card (a.include_one z.anchor.1 z.right z.first z.second p l)
    rw [a.size,z.third.size] at k
    omega
  by_contra l
  have k := card_le_card (a.include_one z.anchor.1 z.left z.first z.third p l)
  rw [a.size,z.second.size] at k
  omega

theorem ThreeBadge.ordinary (z : ThreeBadge A B S T U W X Y) (a : Petal A B R V 22) :
    Touching R S ∨ Touching R T ∨ Touching R U := by
  obtain ⟨p,i⟩ := card_pos.mp (show 0<V.card by rw [a.size];decide)
  have u := a.sub i
  rw [z.cover] at u
  rcases mem_union.mp u with l|l
  · rcases mem_union.mp l with t|t
    · exact .inl (a.hits z.first z.anchor.1 ⟨p,i,(mem_union.mp t).resolve_left
        (disjoint_right.mp a.clear i)⟩)
    exact .inr (.inl (a.hits z.second z.anchor.1 ⟨p,i,t⟩))
  exact .inr (.inr (a.hits z.third z.anchor.1 ⟨p,i,l⟩))

def Links3 (g : Pose) (a e : Trio) :=
  let m := fun i j => Touching ((cap i).image g.map) (cap j)
  (m a.1 e.1 ∨ m a.1 e.2.1 ∧ m a.1 e.2.2) ∧
  (m a.2.1 e.1 ∨ m a.2.1 e.2.1 ∨ m a.2.1 e.2.2) ∧
  (m a.2.2 e.1 ∨ m a.2.2 e.2.1 ∨ m a.2.2 e.2.2)

instance (g : Pose) (a e : Trio) : Decidable (Links3 g a e) := by
  unfold Links3
  dsimp only
  infer_instance

abbrev TriMark (A : Finset Pt) (D : List Pt) (a : Trio) (W X Y : Finset Pt) :=
  ThreeBadge A D.toFinset (cap a.1) (cap a.2.1) (cap a.2.2) W X Y

theorem ThreeBadge.link (z : TriMark A D a W X Y) (q : TriMark B E e F G H)
    (v : B=A.image g.map) : E.toFinset=D.toFinset.image g.map ∧ Links3 g a e := by
  have r : E.toFinset=D.toFinset.image g.map := by
    rw [← funext g.action] at v ⊢
    exact z.anchor.move q.anchor v
  have i := z.first.map g
  have j := z.second.map g
  have k := z.third.map g
  rw [← v,← r] at i j k
  exact ⟨r,q.long i,q.ordinary j,q.ordinary k⟩

end Saddle
end Grow
end Hex.Honey
