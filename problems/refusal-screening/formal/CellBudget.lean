import CellGrid
import Mathlib.Tactic.Choose

/-! Apply the diagram criterion to weighted contacts. The cover at
a contact must avoid both of its ends and cover every other contact. -/
namespace Screening.Cells
open Finset

variable {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
    {I : Finset ι} {S : ι → Finset σ} {b K : ℕ}
    {m : ι → σ → ℕ}

def Avoids (I : Finset ι) (S : ι → Finset σ) (m : ι → σ → ℕ) (K : ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ S i, ∃ P : Finset ι, ∃ Q : Finset σ,
    i ∉ P ∧ j ∉ Q ∧ m i j + P.card + Q.card ≤ K ∧
    ∀ x ∈ I, ∀ y ∈ S x, x ≠ i ∨ y ≠ j → x ∈ P ∨ y ∈ Q

theorem Avoids.reduce (h : Avoids I S m K) :
    ∃ R : ι → σ → Finset ι, ∃ C : ι → σ → Finset σ,
      (∀ i ∈ I, CoverRow I S (S i) (R i) (C i)) ∧
        ∀ i ∈ I, ∀ j ∈ S i, m i j + charge I S R C i j ≤ K+2 := by
  classical
  have one (i : ι) (j : σ) : ∃ A : Finset ι, ∃ B : Finset σ,
      i ∈ I → j ∈ S i →
      (∀ x ∈ I, j ∉ S x → ∀ y ∈ S x, y ∉ S i → x ∈ A ∨ y ∈ B) ∧
      m i j + ((S i).card + (col I S j + (A.card+B.card))) ≤ K+2 := by
    by_cases hi : i ∈ I
    · by_cases hj : j ∈ S i
      · obtain ⟨P,Q,u,v,k,w⟩ := h i hi j hj
        let T := I.filter fun x => j ∈ S x
        refine ⟨P \ T,Q \ S i,fun _ _ => ⟨?_,?_⟩⟩
        · intro x hx no y hy absent
          have z : x ≠ i := by rintro rfl; contradiction
          rcases w x hx y hy (.inl z) with xp|yq
          · exact .inl (mem_sdiff.mpr ⟨xp,fun p => no (mem_filter.mp p).2⟩)
          exact .inr (mem_sdiff.mpr ⟨yq,absent⟩)
        · have a : T ⊆ insert i P := by
            intro x hx
            obtain ⟨ix,jx⟩ := mem_filter.mp hx
            by_cases e : x = i
            · exact mem_insert.mpr (.inl e)
            exact mem_insert.mpr (.inr ((w x ix j jx (.inl e)).resolve_right v))
          have c : S i ⊆ insert j Q := by
            intro y hy
            by_cases e : y = j
            · exact mem_insert.mpr (.inl e)
            exact mem_insert.mpr (.inr ((w i hi y hy (.inr e)).resolve_left u))
          have l := card_sdiff_add_card_eq_card a
          have r := card_sdiff_add_card_eq_card c
          rw [card_insert_of_notMem u] at l
          rw [card_insert_of_notMem v] at r
          have l' := card_le_card (show P \ T ⊆ insert i P \ T from
            sdiff_subset_sdiff (subset_insert _ _) (Subset.refl _))
          have r' := card_le_card (show Q \ S i ⊆ insert j Q \ S i from
            sdiff_subset_sdiff (subset_insert _ _) (Subset.refl _))
          change m i j + ((S i).card + (T.card + ((P \ T).card+(Q \ S i).card))) ≤ K+2
          omega
      exact ⟨∅,∅,fun _ p => (hj p).elim⟩
    exact ⟨∅,∅,fun p => (hi p).elim⟩
  choose R C H using one
  exact ⟨R,C,fun i hi j hj => (H i j hi hj).1,fun i hi j hj => (H i j hi hj).2⟩

theorem contact_budget (h : Avoids I S m K)
    (s : rowCondition I S) (size : ∀ i ∈ I, (S i).card ≤ b) :
    (∑ i ∈ I, ∑ j ∈ S i, m i j) ≤ grid I.card b K := by
  obtain ⟨R,C,valid,g⟩ := h.reduce
  have sum : (∑ i ∈ I, ∑ j ∈ S i, m i j) + diagramCost I (fun i => (S i).card)
      ≤ ∑ i ∈ I, (S i).card * (K+2) := by
    apply le_trans (Nat.add_le_add_left (diagram_le_charge valid s) _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_add_distrib]
    have q := sum_le_sum (s := S i) (fun j hj => g i hi j hj)
    simpa using q
  have u := sum.trans (grid_payment (d := fun i => (S i).card) K size)
  rw [add_comm (diagramCost _ _) (grid _ _ _)] at u
  exact Nat.le_of_add_le_add_right u

end Screening.Cells
