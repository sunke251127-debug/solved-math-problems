import TripleError

/-! Pairs from an h-point core that meet its prescribed t-set. -/
namespace Screening.Hits
open Finset Screening.Pairs Screening.Plane

theorem capacity_choose {b t : ℕ} (ht : 0<t) (h : t ≤ b+1) :
    capacity t b = (b+2).choose 2 - (b+2-t).choose 2 := by
  have a := capacity_formula ht h
  let n := b+2-t
  have hb : b+2=n+t := by unfold n;omega
  have z : n ≥ 1 := by unfold n;omega
  have e : (b+2)*(b+2-1) = 2*capacity t b + n*(n-1) := by
    rw [show b+2-1=b+1 by omega]
    nlinarith [congrArg (fun v => v*v) hb,congrArg (fun v => n*v)
      (show n-1+1=n by omega)]
  change capacity t b = (b+2).choose 2 - n.choose 2
  rw [Nat.choose_two_right,Nat.choose_two_right]
  omega

variable {α : Type} [LinearOrder α] {U T S e : Finset α}

def eligible (U T : Finset α) := U.powersetCard 2 \ (U \ T).powersetCard 2

theorem mem_eligible : e ∈ eligible U T ↔ e ⊆ U ∧ e.card=2 ∧ ∃ x ∈ e, x ∈ T := by
  rw [eligible,mem_sdiff,mem_powersetCard,mem_powersetCard]
  constructor
  · rintro ⟨⟨a,b⟩,n⟩
    refine ⟨a,b,?_⟩
    by_contra! none
    exact n ⟨fun x m => mem_sdiff.mpr ⟨a m,none x m⟩,b⟩
  · rintro ⟨s,k,x,m,h⟩
    exact ⟨⟨s,k⟩,fun a => (mem_sdiff.mp (a.1 m)).2 h⟩

theorem card_eligible {b : ℕ} (p : T ⊆ U) (ht : 0 < T.card) (l : T.card≤b+1)
    (h : U.card=b+2) : (eligible U T).card = capacity T.card b := by
  have s : (U \ T).powersetCard 2 ⊆ U.powersetCard 2 := by
    intro e m
    obtain ⟨u,v⟩ := mem_powersetCard.mp m
    exact mem_powersetCard.mpr ⟨u.trans sdiff_subset,v⟩
  rw [eligible,card_sdiff_of_subset s,card_powersetCard,card_powersetCard,
    card_sdiff_of_subset p,h,capacity_choose ht l]

theorem eligible_mk {u v : α} (p : T ⊆ U) (m : u ∈ T) (n : v ∈ U) (d : u ≠ v) :
    ({u,v} : Finset α) ∈ eligible U T := by
  apply mem_eligible.mpr
  exact ⟨insert_subset (p m) (singleton_subset_iff.mpr n),by simp [d],u,by simp,m⟩

theorem covers_core (p : T ⊆ U) (ht : 0<T.card) (l : T.card<U.card) :
    U ⊆ supp (eligible U T) := by
  intro x m
  obtain ⟨u,a⟩ := card_pos.mp ht
  by_cases d : u=x
  · subst x
    obtain ⟨v,b,n⟩ := exists_mem_notMem_of_card_lt_card l
    have ne : u ≠ v := fun h => n (h ▸ a)
    exact mem_biUnion.mpr ⟨_,eligible_mk p a b ne,mem_insert_self ..⟩
  · exact mem_biUnion.mpr ⟨_,eligible_mk p a m d,show x ∈ ({u,x} : Finset α) by simp⟩

theorem core_minimum (p : T ⊆ U) (l : T.card<U.card) (s : Meets (eligible U T) S) :
    T.card ≤ S.card := by
  by_contra! a
  obtain ⟨u,ut,un⟩ := exists_mem_notMem_of_card_lt_card a
  have sm : (insert u S).card < U.card := by
    have b := card_insert_le u S
    omega
  obtain ⟨v,vm,n⟩ := exists_mem_notMem_of_card_lt_card sm
  have ne : u ≠ v := fun eq => n (mem_insert.mpr (Or.inl eq.symm))
  obtain ⟨x,m,q⟩ := s _ (eligible_mk p ut vm ne)
  rcases mem_insert.mp m with rfl | y
  · exact un q
  · exact n (mem_insert_of_mem ((mem_singleton.mp y) ▸ q))

end Screening.Hits
