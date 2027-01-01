import ObserveTable
import ObserveCovers
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Screening.Observation
open Finset

variable {ι R : Type} [DecidableEq ι]

theorem must_isolate (core : R → Prop) (miss : R → Finset ι) (r : R) (i : ι)
    (diff : ¬ (blocks core miss r (fun _ => true) ↔
                blocks core miss r (fun j => decide (j ≠ i)))) :
    core r ∧ miss r={i} := by
  have p : blocks core miss r (fun j => decide (j ≠ i)) := by
    by_contra q
    apply diff
    constructor
    · rintro ⟨h,k⟩
      exact ⟨h,fun j hj => by have w := k j hj; contradiction⟩
    exact fun v => (q v).elim
  refine ⟨p.1,?_⟩
  have a : ∀ j ∈ miss r, j=i := by
    intro j hj
    simpa using p.2 j hj
  ext j
  rw [mem_singleton]
  refine ⟨a j,?_⟩
  rintro rfl
  by_contra n
  apply diff
  exact ⟨fun _ => p,fun _ => ⟨p.1,fun k hk => (n (a k hk ▸ hk)).elim⟩⟩

theorem charge_distinct (miss : R → Finset ι) (A : Finset R) (B : Finset ι)
    (f : ι → ℕ) (h : ∀ i ∈ B, f i ≤ (A.filter fun r => miss r={i}).card) :
    (A.filter fun r => miss r=∅).card + ∑ i ∈ B, f i ≤ A.card := by
  induction B using Finset.induction_on generalizing A with
  | empty => simpa using (card_filter_le A (fun r => miss r=∅))
  | @insert i B hi ih =>
    let U := A.filter fun r => ¬miss r={i}
    have rest (j : ι) (hj : j ∈ B) :
        U.filter (fun r => miss r={j}) = A.filter (fun r => miss r={j}) := by
      have n : j≠i := fun e => hi (e ▸ hj)
      ext r
      simp only [U,mem_filter]
      refine ⟨fun t => ⟨t.1.1,t.2⟩,?_⟩
      rintro ⟨p,q⟩
      exact ⟨⟨p,by simpa only [q,singleton_inj] using n⟩,q⟩
    have base : U.filter (fun r => miss r=∅) = A.filter (fun r => miss r=∅) := by
      ext r
      simp only [U,mem_filter]
      exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,by simp [t.2]⟩,t.2⟩⟩
    have p := ih U (fun j hj => by rw [rest j hj]; exact h j (mem_insert_of_mem hj))
    rw [base] at p
    rw [sum_insert hi]
    have v := h i (mem_insert_self i B)
    have w : (A.filter (fun r => miss r={i})).card + U.card = A.card :=
      card_filter_add_card_filter_not (s:=A) (fun r => miss r={i})
    omega

end Screening.Observation
