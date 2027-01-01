import TransitionShare
import Mathlib.Data.Finset.Card

/-! Dividing the price of a forced neighbour among eligible missed vertices.
The row and column sets need not have the same type. -/
namespace Screening.Transition
open Finset

theorem share_price {ι α : Type} (rows : Finset ι) (cols : Finset α)
    (price : ι → α → ℝ) (bound : ∀ z ∈ cols, (∑ i ∈ rows, price i z) ≤ 1) :
    (rows.card : ℝ)-cols.card ≤ ∑ i ∈ rows, max 0 (1-∑ z ∈ cols, price i z) := by
  calc
    _ ≤ ∑ i ∈ rows, (1-∑ z ∈ cols, price i z) := by
      rw [sum_sub_distrib,sum_comm,sum_const,nsmul_eq_mul,mul_one]
      have h := sum_le_sum bound
      rw [sum_const,nsmul_eq_mul,mul_one] at h
      exact sub_le_sub_left h _
    _ ≤ _ := sum_le_sum fun i _ => le_max_right _ _

theorem uniform_price {ι : Type} (I P : Finset ι) [DecidableEq ι] {u : ℝ}
    (h : 0 ≤ u) (unit : (P.card : ℝ)*u = 1) :
    (∑ i ∈ I, if i ∈ P then u else 0) ≤ 1 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,← unit]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (show I.filter (fun i => i ∈ P) ⊆ P from
      fun i h => (mem_filter.mp h).2))) h

theorem exclusive_capacity {ι : Type} [DecidableEq ι] {A B I : Finset ι}
    (ha : A ⊆ I) (hb : B ⊆ I) :
    (A \ B).card + (B \ A).card ≤ I.card := by
  have h : Disjoint (A \ B) (B \ A) := disjoint_left.mpr
    fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [← card_union_of_disjoint h]
  exact card_le_card (union_subset (sdiff_subset.trans ha) (sdiff_subset.trans hb))

end Screening.Transition
