import AsterKind

/-! Determine the exceptional leaf and the three ordinary wings from the numbered incidence data of row 21. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
open World Books Grow

namespace Aster
variable {A B : Finset Pt} {D : World} {i j r : D.Area} {t u : D.Gate}
  {s p : Seat} {b : Bool} {F : Chart b} {X Y Z W : List Pt}

structure Layout (D : World) (r : D.Area) (t : D.Gate) : Prop where
  optimal : Optimal D.A 10
  hub : r ∈ D.hubs
  short : ∃ i, D.JoinAt r i t ∧ (D.figures i).q=2
  rest : ∀ u ∈ D.split.neighbors r, u≠t → ∃ j, D.JoinAt r j u ∧ (D.figures j).q=6

theorem layout (h : Kind D.A) : ∃ r t, Layout D r t := by
  have a := h.1
  obtain ⟨P,z⟩ := identify h
  obtain ⟨i,g⟩ := P.full 0 (by decide)
  obtain ⟨r,e⟩ := P.full 1 (by decide)
  obtain ⟨m,y⟩ := pivot P a z e
  obtain ⟨t,_,j⟩ := from_strip P z (s:=[(0,0),(1,1)]) (by decide +kernel)
  have sh : D.JoinAt r i t := join P a z e (by decide +kernel) j
    (by rw [g]; decide) (by omega)
  have q : (D.figures i).q=2 := by
    rw [← (labels D (by decide) a i).2.1,← P.cell i,g]
    rfl
  refine ⟨r,t,a,m,⟨i,sh,q⟩,?_⟩
  intro u p d
  rw [← y] at p
  obtain ⟨s,l,f⟩ := from_gate P z ((mem_both a).mpr (D.at_joint.mp p).2)
  have distinct : s≠[(0,0),(1,1)] := by
    rintro rfl
    have w : i ∈ D.adjacentAreas u := (hit_iff P f i).mp (by rw [g];decide)
    have b := D.at_joint.mpr (show u ∈ D.split.neighbors i ∧ 2≤D.numRegion u from
      ⟨D.at_area.mp w,(D.at_joint.mp p).2⟩)
    rw [sh.own,mem_singleton] at b
    exact d b
  have rule : ∀ s ∈ plan, s≠[(0,0),(1,1)] → ∃ k ∈ s.map Prod.fst,
      k≠1 ∧ k<widths.length ∧ ports (atSize widths k)=6 := by decide +kernel
  obtain ⟨k,v,n,o,c⟩ := rule s l distinct
  obtain ⟨b,x⟩ := P.full k o
  refine ⟨b,join P a z e l f (by rwa [x]) (by rwa [x]),?_⟩
  rw [← (labels D (by decide) a b).2.1,← P.cell b,x]
  exact c

end Aster
end Hex.Honey
