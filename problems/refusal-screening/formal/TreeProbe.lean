import TreeMask

namespace Screening.TreeTests
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {D : Test ι} {w : ℕ}

omit [Fintype ι] in
theorem mark_mem (B : Finset ι) (x : ι → Bool) (i : ι) (a : Bool) :
    (i,a) ∈ B.image (mark x) ↔ i ∈ B ∧ x i=a := by
  simp [mem_image,mark]

def probe (i : ι) : Test ι :=
  ⟨true,false,∅,univ,univ.image (mark (fun _ => false)) ∪
    (univ.erase i).image (mark (fun _ => true))⟩

theorem probe_cap (i : ι) : cost (probe i) ≤ 2*Fintype.card ι+2 := by
  have t := card_erase_add_one (mem_univ i)
  have e := card_union_le (univ.image (mark (fun _ : ι => false)))
    ((univ.erase i).image (mark (fun _ => true)))
  rw [card_image_of_injective _ (mark_inj _),card_image_of_injective _ (mark_inj _),
    card_univ] at e
  rw [card_univ] at t
  simp only [probe,cost,card_empty,card_univ,Fintype.card_bool,if_true,
    Bool.false_eq_true,if_false]
  omega

theorem probe_answer (z : State ι) (i : ι) : hit (probe i) z ↔ z.1 i=true := by
  have j : hit (probe i) z ↔ ∀ t, (false = !(z.1 t)) ∨ (t≠i ∧ true = !(z.1 t)) := by
    simp only [hit,probe,mem_union,mark_mem,mem_erase,mem_univ,true_and,and_true,
      true_or,Bool.false_eq_true,false_or,implies_true]
  rw [j]
  constructor
  · intro h
    have a := h i
    cases p : z.1 i <;> simp_all
  intro a t
  by_cases d : t=i
  · simp [d,a]
  cases z.1 t <;> simp [d]

def gate (W : Finset ι) (x : ι → Bool) : Test ι :=
  ⟨false,true,univ,{true},univ.image (mark x) ∪ W.image (mark (fun i => !(x i)))⟩

theorem gate_cap (W : Finset ι) (x : ι → Bool) :
    cost (gate W x) ≤ 2*Fintype.card ι+2+W.card := by
  have u := card_union_le (univ.image (mark x)) (W.image (mark (fun i => !(x i))))
  rw [card_image_of_injective _ (mark_inj _),card_image_of_injective _ (mark_inj _),
    card_univ] at u
  simp only [cost,gate,card_univ,card_singleton,if_true,Bool.false_eq_true,if_false]
  omega

theorem gate_answer (z : State ι) (W : Finset ι) (x : ι → Bool) :
    hit (gate W x) z ↔ z.2=true ∧ ∀ i ∉ W, z.1 i=x i := by
  simp only [hit,gate,mem_union,mark_mem,mem_univ,mem_singleton,true_and,and_true,
    true_or,Bool.false_eq_true,false_or,implies_true]
  apply and_congr_right
  intro _
  constructor
  · intro e i hi
    exact ((e i).resolve_right (fun p => hi p.1)).symm
  intro e i
  by_cases u : i ∈ W
  · cases x i <;> cases z.1 i <;> simp [u]
  exact .inl (e i u).symm

end Screening.TreeTests
