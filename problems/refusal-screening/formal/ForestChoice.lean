import ForestLift

/-! In the proposed extremal family, a route with exactly one distinguished
point must use a private neighbour. Otherwise two vertices would have to meet
at least three mutually disjoint sets of marks. -/
namespace Screening.Forest
open Finset

variable {V : Type} [DecidableEq V] {S : Finset V} {Z : V → Finset V} {x y : V}

theorem one_label {S : Finset V} (dis : ∀ i ∈ S, ∀ j ∈ S, x ∈ Z i → x ∈ Z j → i = j) :
    (S.filter fun i => x ∈ Z i).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro i hi j hj
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨c,d⟩ := mem_filter.mp hj
  exact dis i a j c b d

theorem need_private (size : 3 ≤ S.card)
    (dis : ∀ i ∈ S, ∀ j ∈ S, ∀ a ∈ Z i, a ∈ Z j → i=j)
    (hit : ∀ i ∈ S, x ∈ S.erase i ∨ y ∈ S.erase i ∨ x ∈ Z i ∨ y ∈ Z i) :
    x ∈ S ∨ y ∈ S := by
  by_contra h
  let A := S.filter (fun i => x ∈ Z i)
  let B := S.filter (fun i => y ∈ Z i)
  have small (a : V) : (S.filter (fun i => a ∈ Z i)).card ≤ 1 :=
    one_label fun i hi j hj => dis i hi j hj a
  have sub : S ⊆ A ∪ B := by
    intro i hi
    rcases hit i hi with w|w|w|w
    · exact False.elim (h (.inl (mem_erase.mp w).2))
    · exact False.elim (h (.inr (mem_erase.mp w).2))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi,w⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi,w⟩))
  have k : S.card ≤ 1+1 :=
    (card_le_card sub).trans ((card_union_le A B).trans (Nat.add_le_add (small x) (small y)))
  omega

theorem classify_external (size : 3 ≤ S.card)
    (dis : ∀ i ∈ S, ∀ j ∈ S, ∀ a ∈ Z i, a ∈ Z j → i=j)
    (apart : ∀ i ∈ S, ∀ a ∈ S, a ∉ Z i)
    (hit : ∀ i ∈ S, x ∈ S.erase i ∨ y ∈ S.erase i ∨ x ∈ Z i ∨ y ∈ Z i) :
    (x ∈ S ∧ y ∈ S) ∨ (x ∈ S ∧ y ∈ Z x) ∨ (y ∈ S ∧ x ∈ Z y) := by
  rcases need_private size dis hit with p|p
  · rcases hit x p with v|v|v|v
    · exact False.elim ((mem_erase.mp v).1 rfl)
    · exact .inl ⟨p,(mem_erase.mp v).2⟩
    · exact False.elim (apart x p x p v)
    exact .inr (.inl ⟨p,v⟩)
  rcases hit y p with v|v|v|v
  · exact .inl ⟨(mem_erase.mp v).2,p⟩
  · exact False.elim ((mem_erase.mp v).1 rfl)
  · exact .inr (.inr ⟨p,v⟩)
  exact False.elim (apart y p y p v)

end Screening.Forest
