import CutTable

/-! Passing from a finite flow certificate to all incidences, including the private ones absent from the weighted tree. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Sections
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate}
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m : ℕ}

variable (P : Numbering D w) {g : Sheet}

theorem shares_read (e : t ∈ both D) :
    shares g (record P t)=(D.adjacentAreas t).val.map (fun i => estimate P g i t) := by
  rw [shares,record,Multiset.map_map]
  simp only [estimate,if_pos e,Function.comp_def,record]

theorem gate_test (r : stack L=actualBook P) (f : Fits g (w,L)) (e : t ∈ both D) :
    (∑ i ∈ D.adjacentAreas t, estimate P g i t)=84*(D.numRegion t-1) ∧
    ∀ i ∈ D.adjacentAreas t, 0<estimate P g i t ∧ estimate P g i t<84 := by
  obtain ⟨s,b,u⟩ := from_gate P r e
  obtain ⟨l,p⟩ := f.1 s b
  have a : s.length=D.numRegion t := by
    rw [← record_length P,← u,stripKey,Multiset.coe_card]
  have z : (given g s : Multiset ℕ)=(D.adjacentAreas t).val.map (fun i => estimate P g i t) :=
    ((shares_eq g s).symm.trans (by rw [u])).trans (shares_read P e)
  constructor
  · rw [a,← Multiset.sum_coe,z] at l
    exact l
  intro i h
  apply p
  apply Multiset.mem_coe.mp
  rw [z]
  exact Multiset.mem_map.mpr ⟨i,h,rfl⟩

theorem price_flow (a : Optimal D.A 10) (r : stack L=actualBook P)
    (f : Fits g (w,L)) : D.SideFlow (estimate P g) := by
  have h : D.A.card=84 := a.2.2.2.trans (formula 10)
  constructor
  · intro i t b
    rw [h]
    by_cases e : t ∈ both D
    · exact ((gate_test P r f e).2 i b).2
    rw [estimate,if_neg e]
    decide
  · intro t
    rw [h]
    by_cases e : t ∈ both D
    · exact (gate_test P r f e).1
    have x := mt (mem_both a).mpr e
    simp [estimate,e,show D.numRegion t-1=0 by omega]
  intro i
  have b := f.2 (P.idx i) (List.mem_range.mpr (P.loc i))
  change account g L (P.idx i)+atSize w (P.idx i)+2*ports (atSize w (P.idx i))=84 at b
  rw [account_eq P g r,P.cell,(labels D (by decide) a i).2.1,add_assoc] at b
  exact b.trans h.symm

end Sections
end Hex.Honey.Books
