import ShoreThree

/-! Lift pairwise contact tests from the numbered ledger back to actual regions; binary means that every shared terminal joins just two regions. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

variable {x : Frame} {w : List ℕ} {L : Ledger}

def Neighbours (x : Frame) (a b : ℕ) :=
    ∃ s ∈ x.2, a ∈ s.map Prod.fst ∧ b ∈ s.map Prod.fst ∧ a≠b

instance (x : Frame) (a b : ℕ) : Decidable (Neighbours x a b) := by
  unfold Neighbours
  infer_instance

theorem read_link (P : Numbering D x.1) (a : Optimal D.A 10) (v : stack x.2=actualBook P)
    (u : D.AdjArea i j) : Neighbours x (P.idx i) (P.idx j) := by
  obtain ⟨h,t,f,g⟩ := u
  obtain ⟨s,m,e⟩ := from_gate P v ((mem_both a).mpr (D.at_joint.mp f).2)
  exact ⟨s,m,(hit_iff P e i).mpr (touches f),(hit_iff P e j).mpr (touches g),
    fun b => h (P.inj b.symm)⟩

theorem all_binary (a : Optimal D.A 10) (v : Realizes D x)
    (w : ∀ s ∈ x.2, s.length=2) : D.Binary := by
  obtain ⟨P,b⟩ := v
  intro t
  rw [D.area_card]
  by_cases h : 2≤D.numRegion t
  · obtain ⟨s,m,e⟩ := from_gate P b ((mem_both a).mpr h)
    rw [← record_length P,← e,stripKey,Multiset.coe_card,w s m]
  omega

theorem state_link (a : Optimal D.A 10) (v : Realizes D x) (u : D.AdjArea i j) :
    ∃ p ∈ List.range x.1.length, ∃ q ∈ List.range x.1.length,
      Neighbours x p q ∧ state D i=RowAt x p ∧ state D j=RowAt x q := by
  obtain ⟨P,h⟩ := v
  exact ⟨_,List.mem_range.mpr (P.loc i),_,List.mem_range.mpr (P.loc j),
    read_link (x:=x) P a h u,state_at (x:=x) P h a i,state_at (x:=x) P h a j⟩

theorem lone_size {n r : ℕ} (v : Realizes D x) (y : ∀ p ∈ List.range x.1.length,
    atSize x.1 p=n → p=r) (b : i.val.card=n) (g : j.val.card=n) : i=j := by
  obtain ⟨P,_⟩ := v
  apply P.inj
  exact (y _ (List.mem_range.mpr (P.loc i)) ((P.cell i).trans b)).trans
    (y _ (List.mem_range.mpr (P.loc j)) ((P.cell j).trans g)).symm

end Hex.Honey.Books
