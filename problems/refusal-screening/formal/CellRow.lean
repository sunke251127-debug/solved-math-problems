import CellDiagram

/-! A fixed row of the bipartite contact graph. A residual cover
may be any vertex cover, so the theorem also applies to a minimum one. -/
namespace Screening.Cells
open Finset

variable {ι σ : Type} [DecidableEq ι] [DecidableEq σ] {I : Finset ι}
  {S : ι → Finset σ} {A : Finset σ} {R : σ → Finset ι} {C : σ → Finset σ}

def other (I : Finset ι) (S : ι → Finset σ) (A : Finset σ) : Finset ι :=
  I.filter fun x => 0 < (A \ S x).card ∧ 0 < (S x \ A).card

def CoverRow (I : Finset ι) (S : ι → Finset σ) (A : Finset σ)
    (R : σ → Finset ι) (C : σ → Finset σ) : Prop :=
  ∀ j ∈ A, ∀ x ∈ I, j ∉ S x → ∀ y ∈ S x, y ∉ A → x ∈ R j ∨ y ∈ C j

def paidRow (A : Finset σ) (R : σ → Finset ι) (x : ι) : ℕ :=
  (A.filter fun j => x ∈ R j).card

theorem row_charge (h : CoverRow I S A R C) {x : ι} (hx : x ∈ I) :
    (A \ S x).card ≤ paidRow A R x + posts A (fun j => (C j).card) (S x \ A).card := by
  let B := A.filter fun j => x ∈ R j
  let E := A.filter fun j => (S x \ A).card ≤ (C j).card
  have v : A \ S x ⊆ B ∪ E := by
    intro j hj
    obtain ⟨u,w⟩ := mem_sdiff.mp hj
    by_cases q : x ∈ R j
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨u,q⟩))
    refine mem_union.mpr (.inr (mem_filter.mpr ⟨u,card_le_card ?_⟩))
    intro y hy
    obtain ⟨l,r⟩ := mem_sdiff.mp hy
    exact (h j u x hx w y l r).resolve_left q
  exact (card_le_card v).trans (card_union_le _ _)

omit [DecidableEq σ] in
theorem paid_total (J : Finset ι) (A : Finset σ) (R : σ → Finset ι) :
    (∑ x ∈ J, paidRow A R x) ≤ ∑ j ∈ A, (R j).card := by
  have e (x : ι) : paidRow A R x = ∑ j ∈ A, if x ∈ R j then 1 else 0 := by
    rw [← sum_filter]
    simp [paidRow]
  simp_rw [e]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_filter]
  have sub : J.filter (fun x => x ∈ R j) ⊆ R j :=
    fun x hx => (mem_filter.mp hx).2
  simpa using card_le_card sub

theorem pay_differences (h : CoverRow I S A R C)
    (sp : Sparse (other I S A) (fun x => (S x).card) A.card) :
    (∑ x ∈ I, min (A \ S x).card (S x \ A).card)
        ≤ ∑ j ∈ A, ((R j).card + (C j).card) := by
  let J := other I S A
  let u x := (A \ S x).card
  let v x := (S x \ A).card
  obtain ⟨f,lab⟩ := sparse_labels sp
  have diff : ∀ x ∈ J, u x + (S x).card = v x + A.card := by
    intro x _
    have e := card_sdiff_add_card_inter A (S x)
    have g := card_sdiff_add_card_inter (S x) A
    rw [inter_comm (S x) A] at g
    unfold u v
    omega
  have p := diagonal_payment (u := u) (v := v) (paid := paidRow A R)
    A (fun j => (C j).card) lab diff (fun x hx => row_charge h (mem_filter.mp hx).1)
  have eq : (∑ x ∈ J, min (u x) (v x)) = ∑ x ∈ I, min (u x) (v x) := by
    refine sum_subset (filter_subset _ _) ?_
    intro x hx bad
    have n : ¬ (0 < u x ∧ 0 < v x) := fun c => bad (mem_filter.mpr ⟨hx,c⟩)
    omega
  rw [sum_add_distrib]
  calc
    _ = ∑ x ∈ J, min (u x) (v x) := eq.symm
    _ ≤ ∑ x ∈ J, (paidRow A R x + (min (u x) (v x) - paidRow A R x)) :=
      sum_le_sum fun x _ => by omega
    _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add (paid_total _ A R) p

end Screening.Cells
