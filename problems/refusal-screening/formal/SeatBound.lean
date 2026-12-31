import SeatArcs
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-! Sharp upper bound for the number of outside labels.
A sparse column costs at most two, and a strong component of the
remaining graph has at most one unary label. -/
namespace Screening.Layers
open Finset
variable {ι σ : Type}
  {V : Finset ι} {E F : Finset σ} {f g : σ → ι} {x y z : ι} {e d : σ}
variable {A U : Finset σ} {Z : σ → ι → Seat} {B : ι → Seat} {i j k : ι}
open Seat

theorem shrink_score {m n : ℕ} (c : m ≤ n) :
    8*n+m^2 ≤ max (8*n) (4*n+n^2) + 4*m := by
  rcases le_total m 4 with h|h
  · have q : m^2 ≤ 4*m := by nlinarith
    omega
  have q : 8*n + m^2 ≤ (4*n+n^2) + 4*m := by nlinarith
  omega

theorem grow_score (n : ℕ) :
    max (8*n) (4*n+n^2) + 8 ≤ max (8*(n+1)) (4*(n+1)+(n+1)^2) := by
  by_cases h : n ≤ 4
  · have q : 4*n+n^2 ≤ 8*n := by nlinarith
    omega
  have q : 4*n+n^2+8 ≤ 4*(n+1)+(n+1)^2 := by nlinarith
  omega

theorem Valid.dense (h : Valid V A B Z)
    (big : ∀ i ∈ V, 2 < (changes A B Z i).card) :
    4*A.card ≤ max (8*V.card) (4*V.card+V.card^2) := by
  classical
  obtain eq|more := V.eq_empty_or_nonempty
  · have t : A = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e m
      have v := h e m
      simp [eq] at v
    simp [t]
  letI : Nonempty ι := ⟨more.choose⟩
  let U := A.filter (fun e => ∃ i ∈ V, Solo A B Z e i)
  let C := A \ U
  have us : U ⊆ A := filter_subset _ _
  have cs : C ⊆ A := sdiff_subset
  have unary (e) (m : e ∈ U) : ∃ i ∈ V, Solo A B Z e i := (mem_filter.mp m).2
  have both (e) (m : e ∈ C) : ∃ i ∈ V, ∃ j ∈ V, PairRow A B Z e i j := by
    rcases h e (cs m) with u|p|⟨i,hi,_,c⟩
    · exact ((mem_sdiff.mp m).2 (mem_filter.mpr ⟨cs m,u⟩)).elim
    · exact p
    exact ((big i hi).not_ge c).elim
  choose! l loc sol using unary
  choose! f src g dst pair using both
  obtain ⟨r,rr⟩ := roots_exist C V f g
  have ar : ArcRows A C B Z f g := pair
  have ran : InRange C V f g := fun e i => ⟨src e i,dst e i⟩
  have u := ar.unary rr us (fun d m x => (mem_sdiff.mp x).2 m) loc sol big
  have v := rr.arcs ran (ar.needed cs)
  have z : C.card + U.card = A.card := card_sdiff_add_card_eq_card us
  have gq := shrink_score (card_image_le (f := r) (s := V))
  omega

theorem Valid.bound (h : Valid V A B Z) :
    4*A.card ≤ max (8*V.card) (4*V.card+V.card^2) := by
  classical
  induction V using Finset.strongInductionOn generalizing A with
  | _ V ih =>
    by_cases m : ∀ i ∈ V, 2 < (changes A B Z i).card
    · exact h.dense m
    push Not at m
    obtain ⟨i,hi,c⟩ := m
    have step := ih (V.erase i) (erase_ssubset hi) (h.reduce i)
    have sub : changes A B Z i ⊆ A := filter_subset _ _
    have cnt := card_sdiff_add_card_eq_card sub
    have k := grow_score (V.erase i).card
    have q := card_erase_add_one hi
    rw [q] at k
    omega

end Screening.Layers
