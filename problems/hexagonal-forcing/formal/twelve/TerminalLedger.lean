import AreaNumbers
import TenCharges
import ChargeWords

/-! One record per terminal and one entry per incident area. The records are invariant under reordering. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Classical
variable {D : World} {w : List ℕ} {i j : D.Area} {t u : D.Gate}
variable (P : Numbering D w)

noncomputable def record (P : Numbering D w) (t : D.Gate) : Stub :=
  (D.adjacentAreas t).val.map fun i => (P.idx i,(D.debit i t).toNat)

theorem record_mem {b : Entry} :
    b ∈ record P t ↔ ∃ i ∈ D.adjacentAreas t, (P.idx i,(D.debit i t).toNat)=b := by
  rw [record,Multiset.mem_map]
  simp only [Finset.mem_val]

theorem record_length (t : D.Gate) :
    (record P t).card=D.numRegion t := by
  rw [record,Multiset.card_map,← Finset.card_def,D.area_card]

theorem unique_indices (t : D.Gate) :
    ((record P t).map Prod.fst).Nodup := by
  rw [record,Multiset.map_map]
  exact (D.adjacentAreas t).nodup.map P.inj

theorem record_sum (a : Optimal D.A 10) (t : D.Gate) (h : 2≤D.numRegion t) :
    ((record P t).map Prod.snd).sum+1=D.numRegion t := by
  have l : Lower (OrderStates D.le) 10 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := D.terminal_debit (by decide) l (D.clean_min a.2.2.1 a.2.2.2).2.1 t
  rw [record,Multiset.map_map]
  change (∑ i ∈ D.adjacentAreas t,(D.debit i t).toNat)+1=D.numRegion t
  have m : ∑ i ∈ D.adjacentAreas t, ((D.debit i t).toNat:ℤ) =
      ∑ i ∈ D.adjacentAreas t, D.debit i t :=
    sum_congr rfl fun _ b => Int.toNat_of_nonneg (restrictions a b h).1
  rw [← Nat.cast_sum] at m
  omega

theorem record_entry (a : Optimal D.A 10) (h : 2≤D.numRegion t)
    (b : Entry) (x : b ∈ record P t) : b ∈ letters w := by
  obtain ⟨i,p,rfl⟩ := (record_mem P).mp x
  obtain ⟨_,u,v,k⟩ := restrictions a p h
  apply List.mem_flatMap.mpr
  refine ⟨P.idx i,List.mem_range.mpr (P.loc i),List.mem_map.mpr
    ⟨(D.debit i t).toNat,List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩,rfl⟩⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  change okay (atSize w (P.idx i)) _
  rw [P.cell,okay]
  omega

end Hex.Honey.Books
