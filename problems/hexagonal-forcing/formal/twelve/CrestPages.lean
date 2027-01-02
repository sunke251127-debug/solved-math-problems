import CrestOrder

/-! Combine lists carrying an intrinsic pair of sides, using the containment test of CrestTrace. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge.Swift
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}


variable {P : Finset Pt → Prop} {F : List Part} {G : List Pose}
  {V : List Page} {p₁ p₂ : Page}

structure Detailed (P : Finset Pt → Prop) (n m : ℕ) (D : List Pt) (Z W : Stock) (w : Part) : Prop where
  holds : ∀ E ∈ w.stock, P E.toFinset
  marks : ∀ E ∈ w.stock, ∃ X Y, Located n m E.toFinset D w.seats.1 w.seats.2 X Y
  distinct : w.stock.Pairwise Distinct
  covers : JoinsAt w.stock D w.seats.1 w.seats.2 Z W
  stats : Measured w.stock w.score

structure ReadPage (P : Finset Pt → Prop) (n m : ℕ) (p : Page) : Prop where
  valid : ∀ E ∈ p.stock, P E.toFinset
  marks : ∀ E ∈ p.stock, ∃ s t X Y, Located n m E.toFinset p.base s t X Y
  apart : p.stock.Pairwise Distinct
  stats : Measured p.stock p.score

theorem Lined.listed (a : Lined P n m D s t L M)
    (l : Accepts D s Z L) (r : Accepts D t W M) (c : Charted false L M d 0) :
    Detailed P n m D Z W ⟨(s,t),layouts false D L M,tally d 0 identity⟩ := by
  refine ⟨?_,?_,a.separated,?_,a.measure c⟩
  · intro E i
    obtain ⟨x,u,y,v,_,f,rfl⟩ := in_layout.mp i
    exact (a.draw x u y v f).1
  · intro E i
    obtain ⟨x,u,y,v,_,f,rfl⟩ := in_layout.mp i
    exact ⟨_,_,(a.draw x u y v f).2⟩
  · intro X i u Y j p q
    obtain ⟨x,h,f⟩ := l _ i u
    obtain ⟨y,z,m⟩ := r _ j p
    apply c.within (fun h => (Bool.false_ne_true h).elim)
    exact ⟨x,h,y,z,by rw [f,m];exact q,by rw [f,m];exact Congruent.refl _⟩

theorem read_page (a : ∀ w ∈ F, Detailed P n m D Z W w) (z : AllTurns D G)
    (r : (F.map Part.seats).Pairwise (Different G)) :
    ReadPage P n m (page D F) := by
  refine ⟨?_,?_,?_,total_stats _ _ _ (fun _ i => (a _ i).stats)⟩
  · intro E i
    obtain ⟨p,h,v⟩ := List.mem_flatMap.mp i
    exact (a p h).holds E v
  · intro E i
    obtain ⟨p,h,v⟩ := List.mem_flatMap.mp i
    exact ⟨_,_,(a p h).marks E v⟩
  refine List.pairwise_flatMap.mpr ⟨fun p i => (a p i).distinct,?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp r)
  intro p q i j f E l J h w
  obtain ⟨g,b⟩ := Congruent.pose_iff.mp w
  obtain ⟨_,_,c⟩ := (a p i).marks E l
  obtain ⟨_,_,v⟩ := (a q j).marks J h
  obtain ⟨u,x,_⟩ := preserved c v b
  exact f _ (z _ u) x

theorem by_list (a : ∀ w ∈ F, Detailed P n m D Z W w) (v : (s,t) ∈ F.map Part.seats) :
    JoinsAt (F.flatMap Part.stock) D s t Z W := by
  obtain ⟨p,h,m⟩ := List.mem_map.mp v
  have q := (a p h).covers
  rw [m] at q
  exact q.mono fun _ i => List.mem_flatMap.mpr ⟨p,h,i⟩

theorem ReadPage.retains (a : ReadPage P d e p₁) (b : ReadPage P d e p₂)
    (x : E ∈ p₁.stock) (y : J ∈ p₂.stock) (c : Congruent E.toFinset J.toFinset) :
    Congruent p₁.base.toFinset p₂.base.toFinset := by
  obtain ⟨g,h⟩ := Congruent.pose_iff.mp c
  obtain ⟨_,_,_,_,u⟩ := a.marks E x
  obtain ⟨_,_,_,_,v⟩ := b.marks J y
  exact Congruent.pose_iff.mpr ⟨_,(preserved u v h).1⟩

theorem apart_pages (w : ∀ p ∈ V, ReadPage P d e p)
    (n : (V.map Page.base).Pairwise Distinct) : (V.flatMap Page.stock).Pairwise Distinct := by
  refine List.pairwise_flatMap.mpr ⟨fun p i => (w p i).apart,?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp n)
  intro x y i j f E l J h t
  exact f ((w x i).retains (w y j) l h t)

theorem collect (w : ∀ p ∈ V, ReadPage P d e p)
    (n : (V.map Page.base).Pairwise Distinct) (u : ∀ A, P A → Within (V.flatMap Page.stock) A) :
    Result P (V.flatMap Page.stock) (total (V.map Page.score)) := by
  refine ⟨⟨?_,apart_pages w n,u⟩,total_stats _ _ _ (fun p i => (w p i).stats)⟩
  intro E h
  obtain ⟨p,i,b⟩ := List.mem_flatMap.mp h
  exact (w p i).valid E b

end Grow.Saddle.Gauge.Swift
end Hex.Honey
