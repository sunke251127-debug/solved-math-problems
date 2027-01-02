import SplitLeaves

/-! Counting exterior support by rows and singleton neighbourhoods. -/
namespace Screening.Split.Direct
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding width
open Screening.Split.Ordering Screening.Split.Wide
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

theorem row_occurs (c : PairCover E T) (u : y ∈ supp E \ T) :
    ∃ j ∈ T, y ∈ row E T j := by
  obtain ⟨m,n⟩ := mem_sdiff.mp u
  obtain ⟨e,em,ym⟩ := mem_biUnion.mp m
  obtain ⟨j,_,rfl⟩ := pair_at c em ym
  exact ⟨j,other_side c em n,mem_sdiff.mpr ⟨adjacency.mp (adjacent.mpr em),n⟩⟩

theorem coverage (c : PairCover E T) (i : α)
    (u : y ∈ (supp E \ T) \ row E T i) :
    2 ≤ ∑ j ∈ T.erase i, ((if y ∈ row E T j \ row E T i then 1 else 0) +
         (if y ∈ leaves E T j then 1 else 0) : ℕ) := by
  obtain ⟨m,n⟩ := mem_sdiff.mp u
  obtain ⟨j,jt,w⟩ := row_occurs c m
  have jt' : j ∈ T.erase i := mem_erase.mpr ⟨fun h => n (h ▸ w),jt⟩
  let f := fun k => ((if y ∈ row E T k \ row E T i then 1 else 0) +
         (if y ∈ leaves E T k then 1 else 0) : ℕ)
  change 2 ≤ ∑ k ∈ T.erase i, f k
  by_cases b : y ∈ leaves E T j
  · refine le_trans ?_ (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) jt')
    simp [f,w,n,b]
  have a : ∃ k ∈ nbr E y, k ≠ j := by
    by_contra! z
    have sub : nbr E y ⊆ {j} := fun _ h => mem_singleton.mpr (z _ h)
    exact b (mem_filter.mpr ⟨w,by simpa using card_le_card sub⟩)
  obtain ⟨k,km,ne⟩ := a
  have kt := other_side c (adjacent.mp km) (mem_sdiff.mp m).2
  have s : y ∈ row E T k := mem_sdiff.mpr ⟨adjacency.mp km,(mem_sdiff.mp m).2⟩
  have kt' : k ∈ T.erase i := mem_erase.mpr ⟨fun h => n (h ▸ s),kt⟩
  have sub : ({k,j} : Finset α) ⊆ T.erase i :=
    insert_subset kt' (singleton_subset_iff.mpr jt')
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => Nat.zero_le _))
  rw [sum_pair ne]
  simp [f,w,s,n,b]

theorem support_two (c : PairCover E T) (i : α) :
    2*((supp E \ T).card:ℚ) ≤ 2*width E T i +
      ∑ j ∈ T.erase i, (diff E T j i + leafCount E T j) := by
  let S := (supp E \ T) \ row E T i
  have bound : 2*S.card ≤
      ∑ j ∈ T.erase i, ((row E T j \ row E T i).card + (leaves E T j).card) := by
    have a := sum_le_sum (s:=S) (f:=fun _ => 2) (fun _ m => coverage c i m)
    rw [sum_const,smul_eq_mul,mul_comm,sum_comm] at a
    refine a.trans (sum_le_sum fun j _ => ?_)
    rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,smul_eq_mul,mul_one,
      sum_const,smul_eq_mul,mul_one]
    exact Nat.add_le_add (card_le_card (fun y m => (mem_filter.mp m).2))
      (card_le_card (fun y m => (mem_filter.mp m).2))
  have sub : row E T i ⊆ supp E \ T :=
    sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  have eq : S.card+(row E T i).card=(supp E \ T).card := card_sdiff_add_card_eq_card sub
  unfold width diff leafCount
  exact_mod_cast (by omega : 2*(supp E \ T).card ≤ 2*(row E T i).card +
      ∑ j ∈ T.erase i, ((row E T j \ row E T i).card + (leaves E T j).card))

theorem support_credit (c : PairCover E T) (i : α) :
    2*((supp E \ T).card:ℚ)/T.card ≤
      2*width E T i/T.card + ∑ j ∈ T.erase i, subsidy E T j i := by
  have z := mul_le_mul_of_nonneg_left (support_two c i)
    (show (0:ℚ) ≤ 1/T.card by positivity)
  unfold subsidy
  rw [← mul_sum]
  rw [mul_add] at z
  convert z using 1 <;> ring

end Screening.Split.Direct
