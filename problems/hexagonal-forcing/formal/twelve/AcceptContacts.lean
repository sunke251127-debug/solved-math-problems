import ExternalPair
import LedgerRows

/-! The finite search over weighted terminal records covers any optimal shape and any choice of perfect matching. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Classical
variable {D : World} {w : List ℕ} {i j : D.Area} {t u : D.Gate}
variable (P : Numbering D w)

variable {L : Ledger}

theorem exits_book (a : Optimal D.A 10) (b : stack L=actualBook P) :
    exits L=true := by
  apply List.all_eq_true.mpr
  intro s m
  apply Bool.or_eq_true_iff.mpr
  by_cases c : s.length=2
  · right
    obtain ⟨t,_,e⟩ := from_strip P b m
    have h : D.numRegion t=2 := by
      rwa [← record_length P,← e,stripKey,Multiset.coe_card]
    obtain ⟨u,z,⟨i,p,q⟩,j,x,y⟩ := exit_pair a h
    obtain ⟨r,v,f⟩ := from_gate P b z
    refine List.any_eq_true.mpr ⟨r,v,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · exact List.any_eq_true.mpr ⟨P.idx i,(hit_iff P f i).mpr p,
        List.contains_iff_mem.mpr ((hit_iff P e i).mpr q)⟩
    refine List.any_eq_true.mpr ⟨P.idx j,(hit_iff P f j).mpr x,?_⟩
    simp [hit_iff P e,y]
  exact .inl (by simp [c])

theorem candidate (a : Optimal D.A 10) :
    ∃ n ∈ [0,1], ∃ L ∈ allBooks w n, select w L=true ∧ stack L=actualBook P := by
  obtain ⟨n,v,L,m,b⟩ := assembly P a
  exact ⟨n,v,L,m,Bool.and_eq_true_iff.mpr ⟨accepts_book P a b,exits_book P a b⟩,b⟩

end Hex.Honey.Books
