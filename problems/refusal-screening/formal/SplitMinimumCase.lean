import SplitSaturation
import SplitExact

/-! Complete internal graphs, and the descent for a nonminimum cover. -/
namespace Screening.Split.Direct
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding width
open Screening.Split.Ordering Screening.Split.Wide
variable {α : Type} [LinearOrder α] {T : Finset α} {i j x y k : α}
variable {E : Fam α} {C : Finset α → Finset α} {e : Finset α}
variable {m : Finset α → ℕ} {s t : ℕ}

theorem complete_case (h : Covered E T m (T.card+s)) (ht : 4 ≤ T.card)
    (hs : T.card ≤ 2*s)
    (minT : Minimum E T) (every : ∀ i ∈ T, ∀ j ∈ T.erase i, j ∈ nbr E i) :
    Score E T m ≤ target T.card s ∧
    (Score E T m = target T.card s → Optimum E T m s) := by
  let u := fun i j => ticket E T s i j + ticket E T s j i
  have ne (i : α) (it : i ∈ T) (j : α) (jm : j ∈ T.erase i) : u i j ≤ 0 :=
    add_nonpos (present ht hs (every i it j jm)).1
      (present ht hs (adjacency.mp (every i it j jm))).1
  have m0 (i : α) (it : i ∈ T) : ∑ j ∈ T.erase i, u i j ≤ 0 :=
    sum_nonpos (ne i it)
  have z : 4*((Score E T m:ℚ)-target T.card s) ≤
      ∑ i ∈ T, ∑ j ∈ T.erase i, (ticket E T s i j+ticket E T s j i) := by
    simp_rw [sum_add_distrib]
    rw [flip T (ticket E T s)]
    linarith only [total_ticket h ht (show 1 ≤ s by omega)]
  have a : (∑ i ∈ T, ∑ j ∈ T.erase i, u i j) ≤ 0 := sum_nonpos m0
  change 4*((Score E T m:ℚ)-target T.card s) ≤ ∑ i ∈ T, ∑ j ∈ T.erase i, u i j at z
  refine ⟨?_,fun eq => ?_⟩
  · exact_mod_cast (by linarith only [a,z] : (Score E T m:ℚ) ≤ target T.card s)
  rw [eq] at z
  have tot : (∑ i ∈ T, ∑ j ∈ T.erase i, u i j) = 0 := by linarith only [a,z]
  have all (i : α) (it : i ∈ T) (j : α) (jm : j ∈ T.erase i) :
      {i,j} ∈ E ∧ row E T j ⊆ row E T i := by
    have v := (sum_eq_zero_iff_of_nonpos (ne i it)).mp
      ((sum_eq_zero_iff_of_nonpos m0).mp tot i it) j jm
    have e := every i it j jm
    unfold u at v
    exact ⟨adjacent.mp e,(present ht hs e).2
      (by linarith only [v,(present ht hs (adjacency.mp e)).1])⟩
  obtain ⟨sub,f⟩ := shape h.shape ht all
  obtain ⟨i,it⟩ := card_pos.mp (show 0 < T.card by omega)
  have row_sub : row E T i ⊆ supp E \ T :=
    sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  have b := (row_pos h.shape minT it).trans (card_le_card row_sub)
  exact filled_exact h sub (by omega) (by omega) f b eq.ge

theorem minimum_case {r : Rates} (h : Covered E T m (T.card+s)) (q : Minimum E T)
    (ht : 4 ≤ T.card) (hs : T.card ≤ 2*s) (p : Prices r T.card s) :
    Score E T m ≤ target T.card s ∧
    (Score E T m = target T.card s → Optimum E T m s) := by
  rcases lt_or_ge (Score E T m) (target T.card s) with lt|ge
  · exact ⟨lt.le,fun eq => (lt.ne eq).elim⟩
  exact complete_case h ht hs q (internal_complete h q ht (by omega) p ge)

theorem smaller (h : Covered E T m t) (q : ¬ Minimum E T) :
    ∃ R : Finset α, R.card+1=T.card ∧ Covered E R m t ∧
       Score E T m ≤ Score E R m+1 := by
  by_cases sub : T ⊆ supp E
  · have z : ¬∀ A : Finset α, Meets E A → T.card ≤ A.card :=
      fun w => q ⟨hit_as_pairs h.shape,w⟩
    push Not at z
    obtain ⟨A,u,a⟩ := z
    have ct : T.card ≤ (A ∪ T).card := card_le_card subset_union_right
    obtain ⟨R,r,_,sz⟩ := exists_subsuperset_card_eq
      (show A ⊆ A ∪ T from subset_union_left)
      (by omega : A.card ≤ T.card-1) (by omega)
    refine ⟨R,by omega,reassign h (fun e em => ?_),?_⟩
    · obtain ⟨x,xm,xa⟩ := u e em
      exact ⟨x,xm,r xa⟩
    have b := card_sdiff_add_card_eq_card sub
    have v := card_sdiff_add_card_inter (supp E) R
    have w : (supp E ∩ R).card ≤ R.card := card_le_card inter_subset_right
    unfold Score
    omega
  obtain ⟨x,xt,xn⟩ := not_subset.mp sub
  have u : Meets E (T.erase x) := by
    intro e em
    obtain ⟨j,jt,je⟩ := (h.shape _ em).2
    have n : j ≠ x := fun eq => xn (mem_biUnion.mpr ⟨_,em,eq ▸ je⟩)
    exact ⟨j,je,mem_erase.mpr ⟨n,jt⟩⟩
  have a := card_erase_add_one xt
  refine ⟨T.erase x,a,reassign h u,?_⟩
  have b := card_le_card (sdiff_subset_sdiff (Subset.refl (supp E)) (erase_subset x T))
  unfold Score
  omega

end Screening.Split.Direct
