import ShoreBook
import Roster12

/-! Assemble measured pages using uniqueness of the recovered pair. Only centre tiles require a separate congruence check. -/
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
  {V : List Page} {p₁ p₂ : Page}

structure VerifiedPage (P : Finset Pt → Prop) (d e : ℕ) (p : Page) : Prop where
  valid : ∀ E ∈ p.stock, P E.toFinset
  marks : ∀ E ∈ p.stock, ∃ s t X Y, Seal d e E.toFinset p.base s t X Y
  apart : p.stock.Pairwise Distinct
  stats : Measured p.stock p.score

theorem make_page (a : ∀ w ∈ F, Checked P d e D Z W w)
    (m : AllTurns D G) (r : (F.map Part.seats).Pairwise (Split G)) :
    VerifiedPage P d e (page D F) := by
  refine ⟨?_,?_,distinct_at a m r,total_stats _ _ _ (fun _ i => (a _ i).stats)⟩
  · intro E h
    obtain ⟨w,i,b⟩ := List.mem_flatMap.mp h
    exact (a w i).holds E b
  intro E h
  obtain ⟨w,i,b⟩ := List.mem_flatMap.mp h
  exact ⟨_,_,(a w i).marks E b⟩

theorem VerifiedPage.retains (a : VerifiedPage P d e p₁) (b : VerifiedPage P d e p₂)
    (x : E ∈ p₁.stock) (y : J ∈ p₂.stock) (c : Congruent E.toFinset J.toFinset) :
    Congruent p₁.base.toFinset p₂.base.toFinset := by
  obtain ⟨g,h⟩ := Congruent.pose_iff.mp c
  obtain ⟨_,_,_,_,u⟩ := a.marks E x
  obtain ⟨_,_,_,_,v⟩ := b.marks J y
  exact Congruent.pose_iff.mpr ⟨_,(allowed_turns u v h).1⟩

theorem separate_pages (w : ∀ p ∈ V, VerifiedPage P d e p)
    (n : (V.map Page.base).Pairwise Distinct) : (V.flatMap Page.stock).Pairwise Distinct := by
  refine List.pairwise_flatMap.mpr ⟨fun p i => (w p i).apart,?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp n)
  intro x y i j f E l J h t
  exact f ((w x i).retains (w y j) l h t)

theorem by_marks (m : ((V.map Page.base).map mark2).Nodup) :
    (V.map Page.base).Pairwise Distinct := by
  refine List.Pairwise.imp ?_ (List.pairwise_map.mp m)
  exact fun ne c => ne c.invariant

structure Result (P : Finset Pt → Prop) (Z : Stock) (v : Tally) : Prop where
  roster : Roster P Z
  census : Measured Z v

theorem assemble (w : ∀ p ∈ V, VerifiedPage P d e p)
    (n : (V.map Page.base).Pairwise Distinct) (u : ∀ A, P A → Within (V.flatMap Page.stock) A) :
    Result P (V.flatMap Page.stock) (total (V.map Page.score)) := by
  refine ⟨⟨?_,separate_pages w n,u⟩,total_stats _ _ _ (fun p i => (w p i).stats)⟩
  intro E h
  obtain ⟨p,i,b⟩ := List.mem_flatMap.mp h
  exact (w p i).valid E b

end Grow.Saddle.Gauge

end Hex.Honey
