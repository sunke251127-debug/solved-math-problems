import CoatBound
import Mathlib.Data.Nat.Choose.Sum

/-! Count all possible answers to successive neighbour queries.
Accepted cells form U, rejected cells form B. The interrogated cell
can depend on all previous answers. -/
namespace Hex.Honey.Grow
open Finset
variable {A U B : Finset Pt}

theorem frontier_cell (u : U.Nonempty) (m : Meets A) (s : U ⊆ A) (l : U.card < A.card) :
    ∃ p ∈ A, p ∉ U ∧ ∃ q ∈ U, Adj q p := by
  by_contra! e
  obtain ⟨r,y⟩ := u
  have t : A ⊆ U := m (· ∈ U) (by
    intro a _ b v g h
    exact by_contra (fun w => e _ v w a h g)) r (s y) y
  exact l.not_ge (card_le_card t)

theorem interview (F : Finset (Finset Pt)) (u : U.Nonempty) (B : Finset Pt)
    (N j : ℕ) (h : ∀ A ∈ F, U ⊆ A ∧ Meets A ∧ A.card=U.card+j ∧
      B ⊆ coat A ∅ ∧ (coat A ∅).card+j ≤ B.card+N) :
    F.card ≤ N.choose j := by
  induction N generalizing j U B F with
  | zero =>
    rcases F.eq_empty_or_nonempty with rfl|⟨A,e⟩
    · simp
    obtain ⟨_,_,_,q,d⟩ := h A e
    have := card_le_card q
    have z : j=0 := by omega
    rw [z,Nat.choose_zero_right]
    apply card_le_one.mpr
    intro X a Y b
    obtain ⟨x,_,f,_⟩ := h X a
    obtain ⟨y,_,g,_⟩ := h Y b
    exact (eq_of_subset_of_card_le x (by omega)).symm.trans (eq_of_subset_of_card_le y (by omega))
  | succ N ih =>
    cases j with
    | zero =>
      rw [Nat.choose_zero_right]
      apply card_le_one.mpr
      intro X a Y b
      obtain ⟨x,_,f,_⟩ := h X a
      obtain ⟨y,_,g,_⟩ := h Y b
      exact (eq_of_subset_of_card_le x (by omega)).symm.trans (eq_of_subset_of_card_le y (by omega))
    | succ j =>
      rcases F.eq_empty_or_nonempty with rfl|⟨A,e⟩
      · simp
      obtain ⟨s,m,c,g,_⟩ := h A e
      obtain ⟨p,v,k,r,z,y⟩ := frontier_cell u m s (by omega)
      have d : p ∉ B := fun a => (in_coat.mp (g a)).2.1 v
      rw [← card_filter_add_card_filter_not (s:=F) (fun M => p ∈ M),Nat.choose_succ_succ]
      apply Nat.add_le_add
      · apply ih _ (insert_nonempty p U) B
        intro X a
        obtain ⟨f,t⟩ := mem_filter.mp a
        obtain ⟨r,m,l,h,b⟩ := h _ f
        rw [card_insert_of_notMem k]
        exact ⟨insert_subset t r,m,by omega,h,by omega⟩
      · apply ih _ u (insert p B)
        intro X a
        obtain ⟨f,t⟩ := mem_filter.mp a
        obtain ⟨r',m,l,h,b⟩ := h _ f
        rw [card_insert_of_notMem d]
        exact ⟨r',m,l,insert_subset (in_coat.mpr ⟨⟨r,r' z,y⟩,t,by simp⟩) h,by omega⟩

end Hex.Honey.Grow
