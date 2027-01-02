import PierStraight
import SailLedger

/-! Classify a centre with distinct left and right branch orders. Only ordered port pairs are compared. -/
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

structure Listed (P : Finset Pt → Prop) (n m : ℕ) (D : List Pt) (Z W : Stock) (w : Part) : Prop where
  check : Checked P (2+n) (2+m) D Z W w
  marks : ∀ E ∈ w.stock, ∃ X Y, Directed n m E.toFinset D w.seats.1 w.seats.2 X Y

theorem Straight.listed (a : Straight P n m D s t L M)
    (l : Accepts D s Z L) (r : Accepts D t W M) (c : Charted false L M d 0) :
    Listed P n m D Z W ⟨(s,t),layouts false D L M,tally d 0 identity⟩ := by
  refine ⟨⟨?_,?_,a.separated,?_,a.measure c⟩,?_⟩
  · intro E i
    obtain ⟨x,u,y,v,_,f,rfl⟩ := in_layout.mp i
    exact (a.draw x u y v f).1
  · intro E i
    obtain ⟨x,u,y,v,_,f,rfl⟩ := in_layout.mp i
    exact ⟨_,_,(a.draw x u y v f).2.witness⟩
  · intro X i u Y j p q
    obtain ⟨x,h,f⟩ := l _ i u
    obtain ⟨y,z,m⟩ := r _ j p
    apply c.within (fun h => (Bool.false_ne_true h).elim)
    exact ⟨x,h,y,z,by rw [f,m];exact q,by rw [f,m];exact Congruent.refl _⟩
  intro E i
  obtain ⟨x,u,y,v,_,f,rfl⟩ := in_layout.mp i
  exact ⟨_,_,(a.draw x u y v f).2⟩

theorem listed_page (a : ∀ w ∈ F, Listed P n m D Z W w) (z : AllTurns D G)
    (r : (F.map Part.seats).Pairwise (Different G)) :
    VerifiedPage P (2+n) (2+m) (page D F) := by
  refine ⟨?_,?_,?_,total_stats _ _ _ (fun _ i => (a _ i).check.stats)⟩
  · intro E i
    obtain ⟨p,h,v⟩ := List.mem_flatMap.mp i
    exact (a p h).check.holds E v
  · intro E i
    obtain ⟨p,h,v⟩ := List.mem_flatMap.mp i
    exact ⟨_,_,(a p h).check.marks E v⟩
  refine List.pairwise_flatMap.mpr ⟨fun p i => (a p i).check.distinct,?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp r)
  intro p q i j f E l J h w
  obtain ⟨g,b⟩ := Congruent.pose_iff.mp w
  obtain ⟨_,_,c⟩ := (a p i).marks E l
  obtain ⟨_,_,v⟩ := (a q j).marks J h
  obtain ⟨u,x⟩ := c.rigid v b
  exact f _ (z _ u) x

theorem listed_cover (a : ∀ w ∈ F, Listed P n m D Z W w) (v : (s,t) ∈ F.map Part.seats) :
    JoinsAt (F.flatMap Part.stock) D s t Z W :=
  cover_at (fun w i => (a w i).check) v

end Grow.Saddle.Gauge

end Hex.Honey
