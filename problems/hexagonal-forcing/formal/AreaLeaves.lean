import AreaLinks

/-! Double counting on the incidence tree after any number of complete
leaf-and-hub deletions. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j x : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area} {r : D.Area}

structure Subtree (S : Finset D.Area) : Prop where
  linked : D.LinkedOn S
  size : S.card=2*(S ∩ D.hubs).card+1
  full : ∀ i ∈ S, i ∈ D.hubs → D.ties S i=D.joint i

theorem start_tree (h : Fintype.card D.Area=2*D.hubs.card+1) : D.Subtree univ :=
  ⟨D.all_linked,by rw [card_univ,univ_inter,h],fun _ _ _ => D.ties_all _⟩

namespace Alternates
variable {D} (a : D.Alternates)
include a

theorem hub_card (m : i ∈ D.hubs) : (D.joint i).card=2 := by
  obtain ⟨b,_,_,s,f,_⟩ := (a.hub m).2 true
  have d := D.atPort.mp (show b ∈ D.ports true i by rw [s];simp)
  let t : D.Gate := ⟨b,D.inTops.mpr (D.in_gate d.2)⟩
  obtain ⟨u,l,e⟩ := a.pair m (t:=t) ((D.near_shared d.1).mpr f)
  have n : t ≠ u := fun p => l (p ▸ rfl)
  simp [e,n]

theorem count_tie (S : Finset D.Area) (t : D.Gate) :
    ((S \ D.hubs).filter fun i => t ∈ D.ties S i).card =
      ((S ∩ D.hubs).filter fun i => t ∈ D.ties S i).card := by
  by_cases e : ∃ i ∈ S, t ∈ D.ties S i
  · obtain ⟨i,m,w⟩ := e
    obtain ⟨p,j,n,d,q⟩ := D.in_ties.mp w
    have z : t ∈ D.ties S j := D.in_ties.mpr ⟨q,i,m,d.symm,p⟩
    have only (x) (r : t ∈ D.ties S x) : x=i ∨ x=j := by
      have s := D.at_area.mpr (D.at_joint.mp (D.in_ties.mp r).1).1
      rwa [a.neighbours p q d.symm,mem_insert,mem_singleton] at s
    have one (A : Finset D.Area) (b : i ∈ A ↔ j ∉ A) :
        (A.filter fun x => t ∈ D.ties S x).card=1 := by
      rw [card_eq_one]
      by_cases u : i ∈ A
      · refine ⟨i,Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_filter.mpr ⟨u,w⟩))⟩
        intro x h
        obtain ⟨v,r⟩ := mem_filter.mp h
        exact mem_singleton.mpr ((only _ r).resolve_right (fun y => b.mp u (y ▸ v)))
      have l : j ∈ A := Classical.byContradiction (fun h => u (b.mpr h))
      refine ⟨j,Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_filter.mpr ⟨l,z⟩))⟩
      intro x h
      obtain ⟨v,r⟩ := mem_filter.mp h
      exact mem_singleton.mpr ((only _ r).resolve_left (fun y => u (y ▸ v)))
    have u := a.opposite p q d.symm
    rw [one _ (by simp only [mem_sdiff,m,n,true_and,u,not_not]),
        one _ (by simp only [mem_inter,m,n,true_and,u])]
  have z (A : Finset D.Area) (s : A ⊆ S) :
      (A.filter fun i => t ∈ D.ties S i)=∅ :=
    not_nonempty_iff_eq_empty.mp fun ⟨i,h⟩ => e ⟨_,s (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  rw [z _ sdiff_subset,z _ inter_subset_left]

set_option maxHeartbeats 300000 in
theorem six_degree (w : D.Subtree S) :
    (∑ i ∈ S \ D.hubs, (D.ties S i).card)=2*(S ∩ D.hubs).card := by
  have e (A : Finset D.Area) :
      (∑ i ∈ A, (D.ties S i).card)=∑ t, (A.filter fun i => t ∈ D.ties S i).card := by
    simp_rw [count_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← count_sum]
    exact congrArg Finset.card (by ext t;rw [mem_filter,and_iff_right (mem_univ t)])
  refine (e _).trans ((sum_congr rfl (fun t _ => a.count_tie S t)).trans ((e _).symm.trans ?_))
  have g (i) (m : i ∈ S ∩ D.hubs) : (D.ties S i).card=2 := by
    obtain ⟨b,d⟩ := mem_inter.mp m
    rw [w.full i b d,a.hub_card d]
  rw [sum_congr rfl g,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

theorem pick_leaf (w : D.Subtree S) (p : 1<S.card) (r : D.Area) :
    ∃ i ∈ S, i ∉ D.hubs ∧ i ≠ r ∧ ∃ t, D.ties S i={t} := by
  by_contra! e
  let L := S \ D.hubs
  have low (i) (m : i ∈ L) : 2 ≤ (D.ties S i).card + if i=r then 1 else 0 := by
    obtain ⟨g,d⟩ := mem_sdiff.mp m
    have y := card_pos.mpr (D.ties_nonempty w.linked p g)
    by_cases h : i=r
    · rw [if_pos h]
      omega
    have z : (D.ties S i).card ≠ 1 := fun k =>
      let ⟨t,s⟩ := card_eq_one.mp k
      e i g d h t s
    omega
  have b := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,a.six_degree w,← count_sum] at b
  have l : (L.filter fun i => i=r).card ≤ 1 := by
    exact card_le_one.mpr fun _ x _ y => (mem_filter.mp x).2.trans (mem_filter.mp y).2.symm
  have z := card_sdiff_add_card_inter S D.hubs
  have h := w.size
  change L.card+_=S.card at z
  omega

end Alternates
end Hex.Honey.World
