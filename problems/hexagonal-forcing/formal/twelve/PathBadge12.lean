import ThreeStamp
import PathAnchor12

/-! The 44-cell arm must meet the 44-cell arm in any second decomposition. The two marked sockets in the target are too far apart for a single socket to straddle them. -/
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


structure PathBadge (A B S T X Y : Finset Pt) : Prop where
  anchor : PathAnchor A B
  cover : A=B ∪ X ∪ Y
  small : Petal A B S X 35
  large : Petal A B T Y 44
  far : Apart S T
  close : World.SingleSeat T

theorem PathBadge.first (z : PathBadge A B S T X Y) (p : Petal A B R U n)
    (f : ¬Touching R T) : U ⊆ X := by
  intro x i
  have l := p.sub i
  rw [z.cover] at l
  have g : x ∉ Y := fun j => f (p.hits z.large z.anchor.1.optimal ⟨x,i,j⟩)
  exact (mem_union.mp ((mem_union.mp l).resolve_right g)).resolve_left
    (disjoint_right.mp p.clear i)

theorem PathBadge.last (z : PathBadge A B S T X Y) (p : Petal A B R U n)
    (f : ¬Touching R S) : U ⊆ Y := by
  intro x i
  have l := p.sub i
  rw [z.cover] at l
  have g : x ∉ X := fun j => f (p.hits z.small z.anchor.1.optimal ⟨x,i,j⟩)
  exact (mem_union.mp l).resolve_left fun h =>
    (mem_union.mp h).elim (disjoint_right.mp p.clear i) g

theorem PathBadge.ordered (z : PathBadge A B S T X Y) (p : Petal A B R U 35)
    (q : Petal A B K V 44) (m : Apart R K) : Touching R S ∧ Touching K T := by
  have hit : Touching K T := by
    by_contra h
    have := card_le_card (z.first q h)
    rw [q.size,z.small.size] at this
    omega
  refine ⟨?_,hit⟩
  by_contra h
  obtain ⟨x,i⟩ := card_pos.mp (show 0<U.card by rw [p.size];decide)
  obtain ⟨r,u,v⟩ := p.hits z.large z.anchor.1.optimal ⟨_,i,z.last p h i⟩
  obtain ⟨l,s,t⟩ := hit
  exact m _ u _ s (z.close _ v _ t)

theorem PathBadge.equal (z : PathBadge A B S T X Y) (p : PathBadge A B S T U V) :
    X=U ∧ Y=V :=
  ⟨eq_of_subset_of_card_le (p.first z.small (no_touch p.far)) (by rw [z.small.size,p.small.size]),
   eq_of_subset_of_card_le (p.last z.large (no_touch p.far.symm)) (by rw [z.large.size,p.large.size])⟩

def Links2 (g : Pose) (a e : Seat × Seat) :=
  Touching ((cap a.1).image g.map) (cap e.1) ∧ Touching ((cap a.2).image g.map) (cap e.2)

instance (g : Pose) (a e : Seat × Seat) : Decidable (Links2 g a e) := by
  unfold Links2
  infer_instance

abbrev PathMark (A : Finset Pt) (D : List Pt) (a : Seat × Seat) (X Y : Finset Pt) :=
  PathBadge A D.toFinset (cap a.1) (cap a.2) X Y

theorem PathBadge.link (z : PathMark A D a X Y) (q : PathMark B E e U V)
    (v : B=A.image g.map) : E.toFinset=D.toFinset.image g.map ∧ Links2 g a e := by
  have r : E.toFinset=D.toFinset.image g.map := by
    rw [← funext g.action] at v ⊢
    exact z.anchor.move q.anchor v
  have i := z.small.map g
  have j := z.large.map g
  rw [← v,← r] at i j
  exact ⟨r,q.ordered i j (forward_far g z.far)⟩

end Saddle
end Grow
end Hex.Honey
