import ContactRoster
import BookFields

/-! The two fields of an incidence table are exactly the number of shared terminals and the local demand. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Classical
variable {D : World} {w : List ℕ} {i j : D.Area} {t u : D.Gate}
variable (P : Numbering D w)

theorem single_term (f : ℕ → ℕ) (t : D.Gate) (i : D.Area) :
    contribution f (P.idx i) (record P t)=
      if i ∈ D.adjacentAreas t then f (D.debit i t).toNat else 0 := by
  rw [contribution,record,Multiset.map_map]
  change (∑ j ∈ D.adjacentAreas t,
    (if P.idx j=P.idx i then f (D.debit j t).toNat else 0))=_
  simp [P.inj.eq_iff]

theorem field_sum {L : Ledger} (a : Optimal D.A 10) (b : stack L=actualBook P)
    (f : ℕ → ℕ) (i : D.Area) :
    field f (P.idx i) L=∑ t ∈ D.joint i, f (D.debit i t).toNat := by
  rw [field_key,b,actualBook,Multiset.map_map]
  change (∑ t ∈ both D, contribution f (P.idx i) (record P t))=_
  have e : ((both D).filter fun t => i ∈ D.adjacentAreas t)=D.joint i := by
    ext t
    rw [mem_filter,mem_both a,D.at_area,D.at_joint,and_comm]
  simp_rw [single_term]
  rw [← sum_filter,e]

theorem degree_read {L : Ledger} (a : Optimal D.A 10) (b : stack L=actualBook P)
    (i : D.Area) : degree (P.idx i) L=(D.joint i).card := by
  rw [degree,field_sum P a b]
  simp

theorem cost_read {L : Ledger} (a : Optimal D.A 10) (b : stack L=actualBook P)
    (i : D.Area) : (cost (P.idx i) L : ℤ)=D.demand i := by
  have l : Lower (OrderStates D.le) 10 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  rw [cost,field_sum P a b,Nat.cast_sum,
    ← D.shared_debit (by decide) l (D.clean_min a.2.2.1 a.2.2.2).2.1 i]
  refine sum_congr rfl ?_
  intro t m
  obtain ⟨r,h⟩ := D.at_joint.mp m
  exact Int.toNat_of_nonneg (restrictions a (D.at_area.mpr r) h).1

end Hex.Honey.Books
