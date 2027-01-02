import ShoreJoint
import GableLetters
import GableSmall
import GableArms29
import CliffFringe26n0

/-! Cover row 29 by the chart at the unique region with positive defect. The frame movement is left explicit. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Gable
open World Grow Grow.Saddle.Gauge
variable {D : World} {i j r l : D.Area} {t u : D.Gate} {k c m v : ℕ}
  {N : List ℕ} {K : Ledger} {s : Strip} {A : Finset Pt} {Z : Stock}

set_option maxRecDepth 36000
set_option maxHeartbeats 29000000

theorem inside29 (h : OfTree 29 D.A) (g : Grow.Gable.Approved Z)
    (m : ∀ R ∈ tripods, Grow.Gable.There Z gableRight29 gableCore22 R) : Within Z D.A := by
  have a := h.1
  obtain ⟨P,v⟩ := h.2.2 D rfl
  obtain ⟨r,pr⟩ := P.full 2 (by decide +kernel)
  have sr : state D r=(10,1,0,6,0) := by
    rw [state_at (x:=sheet 29) P v a r,pr]
    decide +kernel
  obtain ⟨i,pi⟩ := P.full 1 (by decide +kernel)
  have si : state D i=(5,2,2,4,0) := by
    rw [state_at (x:=sheet 29) P v a i,pi]
    decide +kernel
  obtain ⟨j,pj⟩ := P.full 0 (by decide +kernel)
  have sj : state D j=(1,2,2,2,2) := by
    rw [state_at (x:=sheet 29) P v a j,pj]
    decide +kernel
  obtain ⟨l,pl⟩ := P.full 4 (by decide +kernel)
  have sl : state D l=(10,1,0,6,0) := by
    rw [state_at (x:=sheet 29) P v a l,pl]
    decide +kernel
  obtain ⟨q,pq⟩ := P.full 3 (by decide +kernel)
  have sq : state D q=(10,1,0,6,0) := by
    rw [state_at (x:=sheet 29) P v a q,pq]
    decide +kernel
  obtain ⟨t,num,cr,ci,cj,_⟩ := contact3 (K:=(sheet 29).2) (s:=[(0,1),(1,1),(2,0)]) P v pr pi pj
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨u,e⟩ := attach (K:=(sheet 29).2) (s:=[(1,1),(4,0)]) P v pi pl
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (((state_iff a).mp sl).2.1)
  obtain ⟨w,f⟩ := attach (K:=(sheet 29).2) (s:=[(0,1),(3,0)]) P v pj pq
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (((state_iff a).mp sq).2.1)
  obtain ⟨x⟩ := usual a si ci num e (standard_end a sl)
  have n₁ := distinct P pi pr (by decide)
  have n₂ := distinct P pj pr (by decide)
  have n₃ := distinct P pi pj (by decide)
  let z : D.Spoke t j := ⟨q,w,(D.at_joint.mp cj).1,f,unequal num f⟩
  have l₀ : D.Drawn t j z.body gableRight29 := by
    rw [show gableRight29=CliffIn26.stock from rfl]
    exact z.tiny_inner a ((state_iff a).mp sj).2.2.2.1 (standard_end a sq).1 CliffFringe26n0_ok
  let y := z.blade a l₀
  exact D.outermost a x y (D.at_joint.mp cr).1 n₁ n₂ n₃ num
    (six a sr cr) g m ((state_iff a).mp si).2.2.2.2 ((state_iff a).mp sr).2.2.2.2

theorem covers29 (g : Grow.Gable.Approved Z)
    (m : ∀ R ∈ tripods, Grow.Gable.There Z gableRight29 gableCore22 R)
    (A : Finset Pt) (h : OfTree 29 A) : Within Z A := by
  obtain ⟨M,b⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,b⟩
  exact inside29 (D:=D) h g m

end Books.Gable
end Hex.Honey
