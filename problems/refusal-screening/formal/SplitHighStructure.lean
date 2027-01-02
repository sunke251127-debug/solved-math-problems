import SplitHighOwners

/-! When two degrees have small sum, the larger endpoint dominates a
neighbour and must have many leaves. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


theorem large_endpoint (q : Candidate E T m t c) (p : Dominates E v j) :
    t < 2*deg E v := by
  have a := owned q p
  have w : (leaves E v).card ≤ deg E v := card_le_card (filter_subset _ _)
  have hc := q.hc
  have n := pos_left (adjacent.mp p.1)
  by_contra! b
  have d := Nat.mul_le_mul_left c b
  nlinarith [Nat.mul_le_mul_right (deg E v) hc]

theorem source (q : Candidate E T m t c) (n : {a,v} ∈ E) (o : deg E a ≤ deg E v)
    (sm : deg E a+deg E v ≤ t) : ∃ j, Dominates E v j := by
  obtain ⟨j,p,l,g⟩ := isolated q n sm
  have sub := lost_nbr l g
  obtain ⟨x,xm⟩ := has_nbr q.graph.shape p
  have m := sub xm
  simp only [mem_insert,mem_singleton] at m
  rcases m with mx|mx
  · subst a
    have u : Dominates E x j := ⟨flip.mp xm,
      sub.trans (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr
        (mem_insert_of_mem (adjacent.mpr n))))⟩
    have h := large_endpoint q u
    omega
  · subst v
    refine ⟨j,flip.mp xm,sub.trans ?_⟩
    exact insert_subset (mem_insert_of_mem (pair_left n))
      (singleton_subset_iff.mpr (mem_insert_self _ _))

theorem owner_of_empty (n : {a,v} ∈ E) (z : (arm E a v).card=0) :
    Dominates E v a :=
  ⟨pair_left n,sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp z)⟩

theorem restriction (q : Candidate E T m t c) (n : {a,v} ∈ E) (o : deg E a ≤ deg E v)
    (ad : 2 ≤ deg E a) :
    (t < deg E a + deg E v ∧ 1 ≤ (arm E a v).card) ∨
    c*t ≤ c*deg E v + (arm E v a).card := by
  by_cases h : ∃ j, Dominates E v j
  · obtain ⟨j,g⟩ := h
    have sub : leaves E v ⊆ arm E v a := by
      intro x xm
      refine leaves_in_arm q.graph.shape n xm ?_
      rintro rfl
      have := (mem_filter.mp xm).2
      omega
    exact Or.inr ((owned q g).trans (Nat.add_le_add_left (card_le_card sub) _))
  left
  exact ⟨lt_of_not_ge (fun z => h (source q n o z)),by
    by_contra! k
    exact h ⟨a,owner_of_empty n (by omega)⟩⟩

theorem leaf_owner (m : {a,v} ∈ E) (ad : deg E a=1) : Dominates E v a := by
  have s : a ∈ leaves E v := mem_filter.mpr ⟨pair_left m,ad⟩
  exact ⟨pair_left m,fun _ n => mem_insert.mpr (Or.inl (leaf_unique s n))⟩

end Screening.Split.High
