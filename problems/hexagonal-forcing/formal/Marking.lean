import ApplyPanel

namespace Hex
open Finset
variable {C V : Type} [DecidableEq C] [DecidableEq V]
variable {r : V → V → Prop}

structure Allocation (src : C → Finset V) (S : Finset V) (F : Finset C) where
  own : V → C
  claims : ∀ v ∈ S, v ∈ src (own v)
  pref : ∀ v ∈ S, own v ∈ F → ∀ i, v ∈ src i → i ∈ F

omit [DecidableEq C] in
theorem allocate [Nonempty C] (src : C → Finset V) (S : Finset V) (F : Finset C)
    (all : ∀ v ∈ S, ∃ i, v ∈ src i) : Nonempty (Allocation src S F) := by
  classical
  have choose_one (v : V) : ∃ i : C, v ∈ S → v ∈ src i ∧ (i ∈ F → ∀ j, v ∈ src j → j ∈ F) := by
    by_cases hv : v ∈ S
    · by_cases un : ∃ j, v ∈ src j ∧ j ∉ F
      · obtain ⟨j,hj,n⟩ := un
        exact ⟨j,fun _ => ⟨hj,fun h => (n h).elim⟩⟩
      · obtain ⟨j,hj⟩ := all v hv
        exact ⟨j,fun _ => ⟨hj,fun _ k hk => Classical.byContradiction fun ne => un ⟨k,hk,ne⟩⟩⟩
    · exact ⟨Classical.arbitrary C,fun h => (hv h).elim⟩
  choose own spec using choose_one
  exact ⟨own,fun v hv => (spec v hv).1,fun v hv => (spec v hv).2⟩

namespace Allocation
variable {src : C → Finset V} {S : Finset V} {F : Finset C}
    (A : Allocation src S F)
def unmarked (i : C) := ∀ v ∈ src i, A.own v = i
def marks (i : C) := ((src i).filter (fun v => A.own v ≠ i)).card

omit [DecidableEq V] in
theorem pos (sub : ∀ i, src i ⊆ S) {i : C} (h : ¬ A.unmarked i) :
    0 < A.marks i ∧ ∃ v ∈ src i, Shares src v := by
  unfold unmarked at h
  simp only [not_forall] at h
  obtain ⟨v,hv,ne⟩ := h
  have hs : v ∈ S := by
    exact sub i hv
  exact ⟨card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,ne⟩⟩,
    v,hv,A.own v,i,ne,A.claims v hs,hv⟩

theorem total [Fintype C] (sub : ∀ i, src i ⊆ S) :
    (∑ i, A.marks i) + S.card = ∑ i, (src i).card := by
  let U (i : C) := (src i).filter fun v => A.own v=i
  have dis : Set.PairwiseDisjoint (↑(univ : Finset C)) U := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro v x y
    exact ne ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)
  have uni : univ.biUnion U = S := by
    ext v
    rw [mem_biUnion]
    constructor
    · rintro ⟨i,_,hi⟩
      exact sub i (mem_filter.mp hi).1
    · intro hv
      exact ⟨A.own v,mem_univ _,mem_filter.mpr ⟨A.claims _ hv,rfl⟩⟩
  have eq := card_biUnion dis
  rw [uni] at eq
  rw [eq,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [add_comm]
  exact card_filter_add_card_filter_not (fun v => A.own v = i)

end Allocation

namespace Panel
variable (D : Panel C V r)

noncomputable def targets (A : Allocation D.src D.S D.hubs) : Finset C := by
  classical
  exact D.hubs.filter fun i => A.unmarked i ∧ ∃ t ∈ D.snk i, Shares D.snk t

omit [DecidableEq C] in
theorem mem_targets (A : Allocation D.src D.S D.hubs) (i : C) :
    i ∈ D.targets A ↔ i ∈ D.hubs ∧ A.unmarked i ∧ ∃ t ∈ D.snk i, Shares D.snk t := by
  classical
  exact mem_filter

omit [DecidableEq C] in
theorem valid_targets (A : Allocation D.src D.S D.hubs) : D.Plan (D.targets A) where
  sub := fun i hi => ((D.mem_targets A i).mp hi).1
  free := by
    intro i hi x hx j hj
    obtain ⟨hub,um,_⟩ := (D.mem_targets A i).mp hi
    have eq := um x hx
    exact ⟨A.pref x (D.ssub _ hx) (eq.symm ▸ hub) j hj,fun h =>
      (((D.mem_targets A j).mp h).2.1 x hj).symm.trans eq⟩
  witness := fun i hi => ((D.mem_targets A i).mp hi).2.2

end Panel
end Hex
