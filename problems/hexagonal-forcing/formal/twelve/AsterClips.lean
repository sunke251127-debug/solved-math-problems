import AsterPivot
import AsterPosts
import StarAssembly

/-! Classify all four wings after normalizing the unique short leaf. The others must be the six-terminal wings. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
open World Books Grow

namespace Aster
variable {A B : Finset Pt} {D : World} {i j r : D.Area} {t u : D.Gate}
  {s p : Seat} {b : Bool} {F : Chart b} {X Y Z W : List Pt}

structure Wing (D : World) (r : D.Area) {b : Bool} (F : Chart b)
    (s : Seat) (X : List Pt) (n : ℕ) : Prop where
  source : ∃ i t, D.JoinAt r i t ∧ D.Display r t F s ∧ D.wing r i t=X.toFinset.image F.f
  sub : X.toFinset.image F.f ⊆ D.A
  size : (X.toFinset.image F.f).card=n
  dis : Disjoint (D.clip r) (X.toFinset.image F.f)

theorem off (z : D.Display r t F s) (v : D.Display r u F p)
    (a : (Seat.cap s).toFinset≠(Seat.cap p).toFinset) : t≠u := by
  rintro rfl
  have e := congrArg (Finset.image F.inverse.f) (z.2.symm.trans v.2)
  rw [F.unimage,F.unimage] at e
  exact a e

theorem Wing.apart {n m : ℕ} (x : Wing D r F s X n) (y : Wing D r F p Y m)
    (q : (Seat.cap s).toFinset≠(Seat.cap p).toFinset) :
    Apart (X.toFinset.image F.f) (Y.toFinset.image F.f) := by
  obtain ⟨i,t,a,w,h⟩ := x.source
  obtain ⟨j,u,b,z,k⟩ := y.source
  rw [← h,← k]
  exact D.wings_apart r a.own b.own (off w z q)

theorem short_wing (z : Layout D r t) (h : D.clip r=hubCells.toFinset.image F.f)
    (v : D.Display r t F postA) : ∃ X ∈ side2A, Wing D r F postA X 5 := by
  have a := z.optimal
  obtain ⟨i,j,w⟩ := z.short
  have y := D.trim_optimal (by decide) a t
  have c := D.two_leaf (t:=t) (by decide) a w
  obtain ⟨X,m,k⟩ := D.wing_filtered y j h v c add2_checked side2A_pass
  obtain ⟨u,l⟩ := D.wing_size y j.count j.near j.parent
  refine ⟨X,m,⟨i,t,j,v,k⟩,k ▸ u,?_,?_⟩
  · rw [← k,l,(D.clip_counts (by decide) a i).1 w]
  rw [← k]
  exact D.wing_disjoint j.sep j.near j.parent

theorem ordinary (z : Layout D r t) (h : D.clip r=hubCells.toFinset.image F.f)
    (v : D.Display r t F postA)
    (w : ∀ s ∈ starSites, ∃ t ∈ D.split.neighbors r, D.Display r t F s)
    (m : s ∈ starSites) (d : (Seat.cap s).toFinset ≠ (Seat.cap postA).toFinset)
    {L : Stock} (g : PostTest s add6 L) : ∃ X ∈ L, Wing D r F s X 22 := by
  have a := z.optimal
  obtain ⟨u,rn,e⟩ := w s m
  obtain ⟨i,j,c⟩ := z.rest u rn (off e v d)
  have y := D.trim_optimal (by decide) a u
  have q := six_leaf D (by decide) a j.own c
  obtain ⟨X,x,k⟩ := D.wing_filtered y j h e q add6_checked g
  obtain ⟨l,f⟩ := D.wing_size y j.count j.near j.parent
  refine ⟨X,x,⟨i,u,j,e,k⟩,k ▸ l,?_,?_⟩
  · rw [← k,f,(D.clip_counts (by decide) a i).2.2.2 c]
  rw [← k]
  exact D.wing_disjoint j.sep j.near j.parent

end Aster
end Hex.Honey
