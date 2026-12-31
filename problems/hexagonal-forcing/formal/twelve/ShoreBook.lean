import ShoreMeasure

/-! Combine the collision counts and inverse results across all port pairs on one central tile. -/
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

variable {P : Finset Pt → Prop} {F : List Part} {G : List Pose}

structure Checked (P : Finset Pt → Prop) (d e : ℕ) (D : List Pt) (Z W : Stock)
    (a : Part) : Prop where
  holds : ∀ E ∈ a.stock, P E.toFinset
  marks : ∀ E ∈ a.stock, ∃ X Y, Seal d e E.toFinset D a.seats.1 a.seats.2 X Y
  distinct : a.stock.Pairwise Distinct
  covers : JoinsAt a.stock D a.seats.1 a.seats.2 Z W
  stats : Measured a.stock a.score

theorem Grid.checked (a : Grid P d e D s t L M b g)
    (l : Accepts D s Z L) (r : Accepts D t W M) (c : Charted b L M n k) :
    Checked P d e D Z W ⟨(s,t),layouts b D L M,tally n k g⟩ := by
  refine ⟨?_,?_,a.separated,?_,a.measure c⟩
  · intro E i
    obtain ⟨x,u,y,v,_,f,rfl⟩ := in_layout.mp i
    exact (a.draw x u y v f).1
  · intro E i
    obtain ⟨x,u,y,v,_,f,rfl⟩ := in_layout.mp i
    exact ⟨_,_,(a.draw x u y v f).2⟩
  intro X i u Y j p q
  obtain ⟨x,h,f⟩ := l _ i u
  obtain ⟨y,z,m⟩ := r _ j p
  apply c.within a.moves
  exact ⟨x,h,y,z,by rw [f,m];exact q,by rw [f,m];exact Congruent.refl _⟩

theorem distinct_at (a : ∀ w ∈ F, Checked P d e D Z W w) (m : AllTurns D G)
    (r : (F.map Part.seats).Pairwise (Split G)) : (F.flatMap Part.stock).Pairwise Distinct := by
  refine List.pairwise_flatMap.mpr ⟨fun p i => (a p i).distinct,?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp r)
  intro p q i j f E l J h z
  obtain ⟨g,b⟩ := Congruent.pose_iff.mp z
  obtain ⟨_,_,c⟩ := (a p i).marks E l
  obtain ⟨_,_,v⟩ := (a q j).marks J h
  obtain ⟨u,w⟩ := allowed_turns c v b
  exact f _ (m _ u) w

theorem cover_at (a : ∀ w ∈ F, Checked P d e D Z W w) (v : (s,t) ∈ F.map Part.seats) :
    JoinsAt (F.flatMap Part.stock) D s t Z W := by
  obtain ⟨p,h,m⟩ := List.mem_map.mp v
  have q := (a p h).covers
  rw [m] at q
  exact q.mono fun _ i => List.mem_flatMap.mpr ⟨p,h,i⟩

end Grow.Saddle.Gauge

end Hex.Honey
