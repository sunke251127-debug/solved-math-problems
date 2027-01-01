import TreeUpper

namespace Screening.TreeTests
open Finset
open scoped Classical
variable {ι : Type} {A : Finset (Test ι)} {B : (A → Bool) → Finset (Test ι)}
  {b q : ℕ}

def two (A : Finset (Test ι)) (B : (A → Bool) → Finset (Test ι)) (b q : ℕ) :=
  legal A b ∧
  (∀ p, legal (B p) b ∧ A.card+(B p).card ≤ q) ∧
  ∀ z t : State ι, agrees A z t → agrees (B (word A z)) z t → z=t

theorem flatten (s : two A B b q) (p : 1 ≤ q) :
    ∃ F : Finset (Test ι), legal F b ∧ learns F ∧ F.card ≤ q-1+2^(q-1) := by
  obtain ⟨h,k,g⟩ := s
  let all := (univ : Finset (A → Bool)).biUnion B
  refine ⟨A ∪ all,?_,?_,?_⟩
  · intro D hd
    rcases mem_union.mp hd with v|v
    · exact h D v
    obtain ⟨w,_,u⟩ := mem_biUnion.mp v
    exact (k w).1 D u
  · intro z t a
    exact g z t (fun D hd => a D (mem_union_left _ hd))
      (fun D hd => a D (mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,hd⟩)))
  have u : A.card ≤ q := (Nat.le_add_right _ _).trans (k (fun _ => true)).2
  have t := union_limit (univ : Finset (A → Bool)) B (q-A.card) (by
    intro w _
    have j := (k w).2
    omega)
  rw [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at t
  exact (card_union_le _ _).trans ((Nat.add_le_add_left t A.card).trans
    (simulate_bound (by omega) p))

variable [Fintype ι] [DecidableEq ι]

theorem two_lower (s : two A B b q) : Fintype.card ι+1 ≤ q := by
  let fibre := fun p : A → Bool => (univ : Finset (State ι)).filter fun z => word A z=p
  have k : ∀ p ∈ (univ : Finset (A → Bool)), (fibre p).card ≤ 2^(q-A.card) := by
    intro p _
    have r := (s.2.1 p).2
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : (B p).card ≤ q-A.card))
    apply binary_count (fibre p) id (B p)
    intro z hz t ht v
    have f := (mem_filter.mp hz).2
    have e := (mem_filter.mp ht).2
    apply s.2.2 z t (word_iff.mp (f.trans e.symm))
    rw [f]
    exact v
  have v : univ ⊆ (univ : Finset (A → Bool)).biUnion fibre := fun z _ =>
    mem_biUnion.mpr ⟨word A z,mem_univ _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have d := (card_le_card v).trans (union_limit univ fibre _ k)
  have u : A.card ≤ q := (Nat.le_add_right _ _).trans (s.2.1 (fun _ => true)).2
  rw [card_univ,state_count,card_univ,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_coe,← Nat.pow_add,Nat.add_sub_of_le u] at d
  exact to_power _ _ d

noncomputable def readout (p : initial ι → Bool) (i : ι) :=
  p ⟨probe i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

theorem readout_correct (z : State ι) : readout (word (initial ι) z) = z.1 := by
  funext i
  simp [readout,word,probe_answer]

theorem two_upper (g : 2*Fintype.card ι+2 ≤ b) :
    two (initial ι) (fun p => {gate ∅ (readout p)}) b (Fintype.card ι+1) := by
  refine ⟨initial_cap b g,?_,?_⟩
  · intro p
    constructor
    · intro D hd
      rw [mem_singleton] at hd
      subst D
      exact (gate_cap ∅ _).trans (by simpa using g)
    rw [card_singleton]
    exact Nat.succ_le_succ initial_size
  intro z t hz h
  have e := initial_data hz
  have a := h _ (mem_singleton_self _)
  rw [readout_correct,gate_answer,gate_answer,← e] at a
  exact Prod.ext e (Bool.eq_iff_iff.mpr (by simpa using a))

end Screening.TreeTests
