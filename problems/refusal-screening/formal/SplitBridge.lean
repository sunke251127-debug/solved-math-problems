import SplitAllocation

/-! Package the exact probability and incidence estimates for a graph
with specified minimum cover. The witnesses need not be shortest. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s b l : ℕ} {Z : ℚ}
variable {m : Finset α → ℕ}

theorem oriented (c : PairCover E T) (em : e ∈ E) :
    ∃ x y, x ∈ T ∧ e = {x,y} := by
  obtain ⟨x,m,u⟩ := (c _ em).2
  obtain ⟨y,_,f⟩ := pair_at c em u
  exact ⟨x,y,m,f⟩

theorem witness_floor (c : PairCover E T) (q : Minimum E T) (w : Tests E C) (em : e ∈ E) :
    T.card ≤ (C e).card+1 := by
  obtain ⟨x,_,xe⟩ := (c _ em).2
  have a : Meets E (insert x (C e)) := by
    intro g gm
    by_cases h : g=e
    · subst g
      exact ⟨x,xe,mem_insert_self _ _⟩
    obtain ⟨y,ym,z⟩ := w.meet _ em _ (mem_erase.mpr ⟨h,gm⟩)
    exact ⟨y,ym,mem_insert_of_mem z⟩
  have h := q.2 _ a
  rw [card_insert_of_notMem (disjoint_left.mp (w.avoid _ em) xe)] at h
  exact h

theorem degree_cap (c : PairCover E T) (w : Tests E C)
    (cost : ∀ e ∈ E, (C e).card+1 ≤ T.card+s) (j : α) :
    (nbr E j).card ≤ T.card+s := by
  rcases (nbr E j).eq_empty_or_nonempty with a|⟨x,m⟩
  · simp [a]
  · exact (degree_le c w (adjacent.mp m) (by simp)).trans (cost _ (adjacent.mp m))

noncomputable def fraction [Fintype α] (T : Finset α) (E : Fam α)
    (C : Finset α → Finset α) (e : Finset α) := award T univ E C e / T.card

theorem sum_fraction [Fintype α] (c : PairCover E T) (w : Tests E C)
    (h : 0 < T.card) : ∑ e ∈ E, fraction T E C e ≤ 1 := by
  unfold fraction
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (mass _ c w)

theorem margin_eq [Fintype α] (h : 0 < T.card) (xy : x ≠ y) (s : ℕ)
    (m : Finset α → ℕ) (C : Finset α → Finset α) (E : Fam α) :
    margin E T m (target T.card s) (fraction T E C) {x,y} =
      2*T.card * (scale T.card s * award T univ E C {x,y} -
      ((m {x,y}:ℚ)+1/T.card+need E T x/(2*T.card)+need E T y/(2*T.card))) := by
  rw [margin,sum_pair xy,fraction,scale]
  have tp : 0 < (T.card:ℚ) := by exact_mod_cast h
  field_simp
  ring

theorem price_clean (ht : 3 ≤ t) (hs : 1 ≤ s) (a : 1 ≤ b) (u : b ≤ s+1) :
    let Z := scale t s
    (s:ℚ)+2-b+1/t ≤ internalAllocation t s b 0 Z 0 0 ∧
    (s:ℚ)+2-b+1/t ≤ exteriorAllocation t s b 0 Z 0 0 := by
  have h := baseline ht hs a u
  simpa [internalAllocation,exteriorAllocation,insidePrice,outsidePrice,div_eq_mul_inv]
    using h

end Screening.Split.Ordering
