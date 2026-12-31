import ShoreJoint
import GableLetters
import GableSix
import GableArms27
import AllInnerA
import AllInnerB
import AllInnerC
import AllInnerD
import AllInnerE

/-! Cover row 27 by the chart at the unique region with positive defect. The frame movement is left explicit. -/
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

theorem inside27 (h : OfTree 27 D.A) (g : Grow.Gable.Approved Z)
    (m : ∀ R ∈ tripods, Grow.Gable.Here Z gableRight27 gableCore5 R) : Within Z D.A := by
  have a := h.1
  obtain ⟨P,v⟩ := h.2.2 D rfl
  obtain ⟨r,pr⟩ := P.full 0 (by decide +kernel)
  have sr : state D r=(1,1,0,2,2) := by
    rw [state_at (x:=sheet 27) P v a r,pr]
    decide +kernel
  obtain ⟨i,pi⟩ := P.full 1 (by decide +kernel)
  have si : state D i=(5,2,2,4,0) := by
    rw [state_at (x:=sheet 27) P v a i,pi]
    decide +kernel
  obtain ⟨j,pj⟩ := P.full 2 (by decide +kernel)
  have sj : state D j=(10,2,2,6,0) := by
    rw [state_at (x:=sheet 27) P v a j,pj]
    decide +kernel
  obtain ⟨l,pl⟩ := P.full 3 (by decide +kernel)
  have sl : state D l=(10,1,0,6,0) := by
    rw [state_at (x:=sheet 27) P v a l,pl]
    decide +kernel
  obtain ⟨q,pq⟩ := P.full 4 (by decide +kernel)
  have sq : state D q=(10,1,0,6,0) := by
    rw [state_at (x:=sheet 27) P v a q,pq]
    decide +kernel
  obtain ⟨t,num,cr,ci,cj,zero⟩ := contact3 (K:=(sheet 27).2) (s:=[(0,0),(1,1),(2,1)]) P v pr pi pj
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨u,e⟩ := attach (K:=(sheet 27).2) (s:=[(1,1),(3,0)]) P v pi pl
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (((state_iff a).mp sl).2.1)
  obtain ⟨w,f⟩ := attach (K:=(sheet 27).2) (s:=[(2,1),(4,0)]) P v pj pq
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    (((state_iff a).mp sq).2.1)
  obtain ⟨x⟩ := usual a si ci num e (standard_end a sl)
  have n₁ := distinct P pi pr (by decide)
  have n₂ := distinct P pj pr (by decide)
  have n₃ := distinct P pi pj (by decide)
  let z : D.Spoke t j := ⟨q,w,(D.at_joint.mp cj).1,f,unequal num f⟩
  have key : z.NeutralSix := by
    obtain ⟨_,n,d,b,v⟩ := (state_iff a).mp sj
    have ne : t≠w := (unequal num f).symm
    have e₁ : D.joint j={t,w} := by
      symm
      exact eq_of_subset_of_card_le
        (insert_subset cj (singleton_subset_iff.mpr f.joint)) (by simp [n,ne])
    have price := D.joint_cost_two (by decide) a e₁ ne
    have v₀ := (mem_filter.mp zero).2
    refine ⟨?_,b,v,zero,mem_filter.mpr ⟨f.joint,?_⟩,(standard_end a sq).1⟩
    · unfold demand gap at d
      omega
    change D.valence j w=0
    omega
  have l₀ : D.Drawn t j z.body gableRight27 := by
    rw [show gableRight27=InnerPath6.stock from rfl]
    exact z.neutral_body num a key innerA_cover innerB_cover innerC_cover innerD_cover innerE_cover
  let y := z.blade a l₀
  exact D.centered a x y (D.at_joint.mp cr).1 n₁ n₂ n₃ num
    (rear a sr cr num) g m ((state_iff a).mp si).2.2.2.2 ((state_iff a).mp sj).2.2.2.2

theorem covers27 (g : Grow.Gable.Approved Z)
    (m : ∀ R ∈ tripods, Grow.Gable.Here Z gableRight27 gableCore5 R)
    (A : Finset Pt) (h : OfTree 27 A) : Within Z A := by
  obtain ⟨M,b⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,b⟩
  exact inside27 (D:=D) h g m

end Books.Gable
end Hex.Honey
