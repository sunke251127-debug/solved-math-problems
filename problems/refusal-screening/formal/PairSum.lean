import PairVertex

namespace Screening.Pairs
open Finset Equiv
variable {α β : Type} [LinearOrder α] [Fintype α] {F : Fam α} {C : Finset α → Finset α}
variable {k n H : ℕ} {V : Finset α}

omit [Fintype α] in
theorem countInc (I : Finset β) (w : β → Finset α) (A : β → ℕ)
    (u : ∀ p ∈ I, w p ⊆ V) (z : ∀ p ∈ I, (w p).card = k) :
    ∑ v ∈ V, ∑ p ∈ I with v ∈ w p, A p = k * ∑ p ∈ I, A p := by
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun p pm => ?_
  have e : V.filter (fun v => v ∈ w p) = w p := by
    ext v
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨u p pm h,h⟩⟩
  rw [←sum_filter,e,sum_const,z p pm,Nat.nsmul_eq_mul]

theorem Sys.totalAt (s : Sys F C k n) :
    ∑ v ∈ F.biUnion id, (atPoint F C v).card = (k-1)*(defects F C).card := by
  have E := countInc (V:=F.biUnion id) (k:=k-1) (defects F C)
    (fun p => p.1.erase p.2.1) (fun _ => 1) (by
      intro p m x xm
      exact mem_biUnion.mpr ⟨p.1,(defectH m).1,(mem_erase.mp xm).2⟩) (by
      intro p m
      rw [card_erase_of_mem (defectH m).2.1,s.size _ (defectH m).1])
  simpa only [sum_const,Nat.nsmul_eq_mul,mul_one,atPoint,mem_erase,and_comm] using E

theorem Sys.totalPay (s : Sys F C k n) (H : ℕ) :
    ∑ v ∈ F.biUnion id, ∑ p ∈ link F v, payment C n H p =
       k * ∑ p ∈ F, payment C n H p :=
  countInc F id (payment C n H)
    (fun p m _ xm => mem_biUnion.mpr ⟨p,m,xm⟩) s.size

theorem Sys.balance (s : Sys F C k n) (r : Major k n H) :
    (∑ p ∈ F, payment C n H p) +
      (∑ p ∈ F, (n-wid C p)) * Fintype.card (Perm α) = H * (used F C).card := by
  rw [sum_mul,←sum_add_distrib,s.countUsed,mul_sum]
  refine sum_congr rfl fun p m => ?_
  exact Nat.sub_add_cancel ((Nat.le_add_left ..).trans (s.charge m r))

theorem Sys.bill (s : Sys F C k n) (r : Major k n H) (hk : 2 ≤ k)
    (en : 4*k ≤ n) (nn : 16 ≤ n) :
    (F.biUnion id).card*(n*(k*Fintype.card (Perm α))) ≤
    n*(k*∑ p ∈ F, payment C n H p) +
    16*(k-1)*((k-1)*(defects F C).card)*(k*Fintype.card (Perm α)) := by
  have L := sum_le_sum (s:=F.biUnion id) (fun _ m => s.point r hk en nn m)
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,←mul_sum,s.totalPay,←sum_mul,
    ←mul_sum,s.totalAt] at L
  exact L
end Screening.Pairs
