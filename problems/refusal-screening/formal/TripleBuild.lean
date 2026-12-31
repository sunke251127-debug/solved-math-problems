import TripleCore

/-! Give each prescribed pair a disjoint group of m private vertices. -/
namespace Screening.Hits
open Finset Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {U T e : Finset α} {m K : ℕ}
  {P : Finset α → Finset α}

structure Groups (U T : Finset α) (P : Finset α → Finset α) (m : ℕ) : Prop where
  sub : T ⊆ U
  ht : 0 < T.card
  few : T.card < U.card
  pos : 0 < m
  size : ∀ e ∈ eligible U T, (P e).card=m
  away : ∀ e ∈ eligible U T, Disjoint U (P e)
  diff : ∀ e ∈ eligible U T, ∀ f ∈ eligible U T, e≠f → Disjoint (P e) (P f)

def fan (U T : Finset α) (P : Finset α → Finset α) : Fam α :=
  (eligible U T).biUnion fun i => (P i).image (fun y => insert y i)

theorem mem_fan :
    e ∈ fan U T P ↔ ∃ i ∈ eligible U T, ∃ y ∈ P i, insert y i = e := by
  simp [fan]

theorem fan_rank (U T : Finset α) (P : Finset α → Finset α) :
    Ranked (fan U T P) 3 := by
  intro e m
  obtain ⟨i,p,y,_,rfl⟩ := mem_fan.mp m
  exact (card_insert_le y i).trans (by rw [(mem_eligible.mp p).2.1])

theorem Groups.some (a : Groups U T P m) (p : e ∈ eligible U T) :
    (P e).Nonempty := card_pos.mp ((a.size e p).symm ▸ a.pos)

theorem Groups.minimum (a : Groups U T P m) : Minimum (fan U T P) T := by
  refine ⟨?_,?_⟩
  · intro e em
    obtain ⟨i,p,y,_,rfl⟩ := mem_fan.mp em
    obtain ⟨u,ui,ut⟩ := (mem_eligible.mp p).2.2
    exact ⟨u,mem_insert_of_mem ui,ut⟩
  intro S sm
  -- Project one private vertex of each group back to the core.
  have project : ∀ x : α, ∃ y : α, (x ∈ U → y=x) ∧
      ∀ i ∈ eligible U T, x ∈ P i → y ∈ i := by
    intro x
    by_cases h : ∃ i ∈ eligible U T, x ∈ P i
    · obtain ⟨i,p,q⟩ := h
      obtain ⟨u,ui,_⟩ := (mem_eligible.mp p).2.2
      refine ⟨u,fun h => (disjoint_left.mp (a.away i p) h q).elim,?_⟩
      intro j jm xj
      have eq : i=j := by
        by_contra d
        exact disjoint_left.mp (a.diff i p j jm d) q xj
      exact eq ▸ ui
    · exact ⟨x,fun _ => rfl,fun i p q => (h ⟨i,p,q⟩).elim⟩
  choose f fix map using project
  have hit : Meets (eligible U T) (S.image f) := by
    intro i p
    obtain ⟨y,ym⟩ := a.some p
    obtain ⟨v,ve,vs⟩ := sm _ (mem_fan.mpr ⟨i,p,y,ym,rfl⟩)
    refine ⟨f v,?_,mem_image_of_mem f vs⟩
    rcases mem_insert.mp ve with rfl | mem
    · exact map _ i p ym
    · rw [fix _ ((mem_eligible.mp p).1 mem)]
      exact mem
  exact (core_minimum a.sub a.few hit).trans card_image_le

theorem Groups.tag (a : Groups U T P m) (cost : U.card+m=K+2) :
    Tagged (fan U T P) (K-1) := by
  intro e em
  obtain ⟨i,p,y,yp,rfl⟩ := mem_fan.mp em
  obtain ⟨sub,ic,_⟩ := mem_eligible.mp p
  let B := (U \ i) ∪ (P i).erase y
  refine ⟨B,?_,?_,?_⟩
  · have z := card_union_le (U \ i) ((P i).erase y)
    rw [card_sdiff_of_subset sub,card_erase_of_mem yp,a.size i p,ic] at z
    have sm := card_le_card sub
    have mp := a.pos
    apply z.trans
    omega
  · refine disjoint_left.mpr fun x xe xm => ?_
    rcases mem_insert.mp xe with rfl | xi
    · rcases mem_union.mp xm with h | h
      · exact disjoint_left.mp (a.away i p) (mem_sdiff.mp h).1 yp
      · exact (mem_erase.mp h).1 rfl
    · rcases mem_union.mp xm with h | h
      · exact (mem_sdiff.mp h).2 xi
      · exact disjoint_left.mp (a.away i p) (sub xi) (mem_erase.mp h).2
  · intro f fm
    obtain ⟨ne,h⟩ := mem_erase.mp fm
    obtain ⟨j,jm,w,wm,rfl⟩ := mem_fan.mp h
    by_cases eq : j=i
    · subst j
      have n : w≠y := by rintro rfl;contradiction
      exact ⟨w,mem_insert_self ..,mem_union_right _ (mem_erase.mpr ⟨n,wm⟩)⟩
    · obtain ⟨s,jc,_⟩ := mem_eligible.mp jm
      obtain ⟨x,xj,n⟩ := differ (jc.trans ic.symm) eq
      exact ⟨x,mem_insert_of_mem xj,mem_union_left _ (mem_sdiff.mpr ⟨s xj,n⟩)⟩

theorem Groups.support (a : Groups U T P m) :
    U.card + m*(eligible U T).card ≤ (supp (fan U T P)).card := by
  let E := eligible U T
  have cover : U ∪ E.biUnion P ⊆ supp (fan U T P) := by
    intro x hx
    rcases mem_union.mp hx with u | v
    · obtain ⟨i,p,h⟩ := mem_biUnion.mp (covers_core a.sub a.ht a.few u)
      obtain ⟨y,ym⟩ := a.some p
      exact mem_biUnion.mpr ⟨_,mem_fan.mpr ⟨i,p,y,ym,rfl⟩,mem_insert_of_mem h⟩
    · obtain ⟨i,p,y⟩ := mem_biUnion.mp v
      exact mem_biUnion.mpr ⟨_,mem_fan.mpr ⟨i,p,x,y,rfl⟩,mem_insert_self ..⟩
  have d : Disjoint U (E.biUnion P) := by
    refine disjoint_left.mpr fun x xu h => ?_
    obtain ⟨i,p,xi⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (a.away i p) xu xi
  have c := card_le_card cover
  rw [card_union_of_disjoint d,card_biUnion
    (show (E : Set (Finset α)).PairwiseDisjoint P from
      fun i p j q n => a.diff i p j q n)] at c
  rw [sum_congr rfl a.size,sum_const,Nat.nsmul_eq_mul,mul_comm E.card] at c
  exact c

end Screening.Hits
