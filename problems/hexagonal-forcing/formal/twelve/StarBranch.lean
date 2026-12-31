import StarLeaves
import FourPosts
import HubSelect
import LeafCoverage
import Tails6

/-! An attached six-port wing in the hub frame. Attachments at different posts are apart. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

variable {c : Bool} {F : Chart c} {s p : Seat} {X Y : List Pt}

structure StarBranch (r : D.Area) {d : Bool} (F : Chart d) (s : Seat) (X : List Pt) : Prop where
  source : ∃ i t, D.JoinAt r i t ∧ D.Display r t F s ∧
    D.wing r i t=X.toFinset.image F.f
  sub : X.toFinset.image F.f ⊆ D.A
  size : (X.toFinset.image F.f).card=22
  dis : Disjoint (D.clip r) (X.toFinset.image F.f)

theorem star_prop (a : Optimal D.A 12) (z : D.Tree12 r .star4)
    (b : D.clip r=hubCells.toFinset.image F.f)
    (w : ∀ s ∈ starSites, ∃ t ∈ D.split.neighbors r, D.Display r t F s)
    (m : s ∈ starSites) {L : Stock} (v : PostTest s add6 L) :
    ∃ X ∈ L, D.StarBranch r F s X := by
  obtain ⟨t,rn,e⟩ := w s m
  obtain ⟨i,n,d⟩ := z.star_leaf a rn
  have ht := D.trim_optimal (by decide) a t
  have f := six_leaf D (by decide) a n.own d.1
  obtain ⟨X,u,k⟩ := D.wing_filtered ht n b e f add6_checked v
  obtain ⟨q,y⟩ := D.wing_size ht n.count n.near n.parent
  refine ⟨X,u,⟨i,t,n,e,k⟩,k ▸ q,?_,?_⟩
  · rw [← k,y,(D.clip_counts (by decide) a i).2.2.2 d.1]
  rw [← k]
  exact D.wing_disjoint n.sep n.near n.parent

theorem star_apart (x : D.StarBranch r F s X) (y : D.StarBranch r F p Y)
    (q : (Seat.cap s).toFinset≠(Seat.cap p).toFinset) :
    Apart (X.toFinset.image F.f) (Y.toFinset.image F.f) := by
  obtain ⟨i,t,a,w,h⟩ := x.source
  obtain ⟨j,u,b,z,k⟩ := y.source
  rw [← h,← k]
  refine D.wings_apart r a.own b.own ?_
  rintro rfl
  have e := congrArg (Finset.image F.inverse.f) (w.2.symm.trans z.2)
  rw [F.unimage,F.unimage] at e
  exact q e

end Hex.Honey.World
