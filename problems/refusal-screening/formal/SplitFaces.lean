import SplitPass

/-! The converse construction allows every collection of optional core triples. -/
namespace Screening.Split.Recovery
open Finset Screening.Hits Screening.Pairs Screening.Plane Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {X T S e f B : Finset α} {x y z : α}
  {H G A : Fam α} {m K s : ℕ} {P : Finset α → Finset α}

theorem between_min (a : Groups X T P m) (b : Between H X T P) :
    Minimum H T := by
  refine ⟨?_,fun S h => a.minimum.2 _ (h.down b.1)⟩
  intro f p
  rcases b.2 _ p with q|q
  · exact a.minimum.1 _ q
  · exact q.2.2

theorem between_rank (b : Between H X T P) : Ranked H 3 := by
  intro f p
  rcases b.2 _ p with q|q
  · exact fan_rank _ _ _ f q
  · exact q.2.1.le

theorem between_pass (_a : Groups X T P m) (b : Between H X T P) :
    Pass H X T P := by
  intro e p f fm
  obtain ⟨_,two,_⟩ := mem_eligible.mp p
  rcases b.2 _ fm with q|q
  · obtain ⟨i,ip,y,yp,rfl⟩ := mem_fan.mp q
    by_cases n : i=e
    · subst i
      exact ⟨y,mem_insert_self ..,mem_union_right _ yp⟩
    · obtain ⟨u,ui,no⟩ := differ ((mem_eligible.mp ip).2.1.trans two.symm) n
      exact ⟨u,mem_insert_of_mem ui,mem_union_left _ (mem_sdiff.mpr
        ⟨(mem_eligible.mp ip).1 ui,no⟩)⟩
  · obtain ⟨u,uf,no⟩ := exists_mem_notMem_of_card_lt_card (show e.card<f.card by
      rw [two,q.2.1];decide)
    exact ⟨u,uf,mem_union_left _ (mem_sdiff.mpr ⟨q.1 uf,no⟩)⟩

theorem proposal_min (a : Groups X T P m) (b : Between H X T P)
    (cost : X.card+m=K+2) (mp : 2 ≤ m) (p : e ∈ eligible X T) :
    MinimalHit H (proposal X P e) := by
  refine ⟨between_pass a b _ p,?_⟩
  intro x xp hit
  have d : Disjoint e ((proposal X P e).erase x) := by
    refine disjoint_left.mpr fun y ye ym => ?_
    rcases mem_union.mp (mem_erase.mp ym).2 with h|h
    · exact (mem_sdiff.mp h).2 ye
    · exact disjoint_left.mp (a.away _ p) ((mem_eligible.mp p).1 ye) h
  have lt := card_erase_lt_of_mem xp
  have le := lt.le.trans (proposed_size a p cost).le
  have eq := forced_proposal a cost mp p (hit.down b.1) d le
  exact lt.ne (congrArg card eq)

theorem minimum_minimal (q : Minimum H T) : MinimalHit H T := by
  exact ⟨q.1,fun _ p h => (card_erase_lt_of_mem p).not_ge (q.2 _ h)⟩

theorem omit_min (a : Groups X T P m) (b : Between H X T P) (xt : x ∈ T) :
    MinimalHit H (X.erase x) := by
  constructor
  · intro f fm
    have two : ∃ i ⊆ f, i ⊆ X ∧ 2 ≤ i.card := by
      rcases b.2 _ fm with q|q
      · obtain ⟨e,p,y,_,rfl⟩ := mem_fan.mp q
        exact ⟨e,subset_insert _ _,(mem_eligible.mp p).1,(mem_eligible.mp p).2.1.ge⟩
      · exact ⟨f,Subset.rfl,q.1,by rw [q.2.1];decide⟩
    obtain ⟨i,if',ix,ic⟩ := two
    obtain ⟨y,yi,n⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset α).card < i.card by rw [card_singleton];omega)
    exact ⟨y,if' yi,mem_erase.mpr ⟨fun h => n (mem_singleton.mpr h),ix yi⟩⟩
  · intro y ym hit
    obtain ⟨n,yx⟩ := mem_erase.mp ym
    have p := eligible_mk a.sub xt yx (Ne.symm n)
    obtain ⟨z,zp⟩ := a.some p
    obtain ⟨u,um,us⟩ := hit _ (b.1 (mem_fan.mpr ⟨_,p,z,zp,rfl⟩))
    obtain ⟨yn,w⟩ := mem_erase.mp us
    obtain ⟨xn,ux⟩ := mem_erase.mp w
    simp only [mem_insert,mem_singleton] at um
    have eq := um.resolve_right (not_or.mpr ⟨xn,yn⟩)
    exact disjoint_left.mp (a.away _ p) (eq ▸ ux) zp

end Screening.Split.Recovery
