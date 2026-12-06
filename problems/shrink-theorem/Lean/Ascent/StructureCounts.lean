import Ascent.Structure
import Ascent.Words
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat

namespace Ascent

/-- Left endpoints of the adjacent ascents of a nonempty word. -/
def riseLetters (a : Nat) : List Nat → List Nat
  | [] => []
  | c :: w => if a < c then a :: riseLetters c w else riseLetters c w

private theorem riseLetters_length (a : Nat) (w : List Nat) :
    (riseLetters a w).length = risesFrom a w := by
  induction w generalizing a with
  | nil => rfl
  | cons c w ih =>
    by_cases h : a < c <;> simp [riseLetters, risesFrom, h, ih, Nat.add_comm]

private theorem riseLetters_witness {x a : Nat} {w : List Nat} (hx : x ∈ riseLetters a w) :
    x ∈ a::w ∧ ∃ y ∈ a::w, x < y := by
  induction w generalizing a with
  | nil => simp [riseLetters] at hx
  | cons c w ih =>
    have tail (h : x ∈ riseLetters c w) : x ∈ a::c::w ∧ ∃ y ∈ a::c::w, x < y := by
      obtain ⟨hx,y,hy,hlt⟩ := ih h
      exact ⟨List.mem_cons_of_mem a hx, y, List.mem_cons_of_mem a hy, hlt⟩
    by_cases h : a < c
    · simp only [riseLetters, if_pos h, List.mem_cons] at hx
      rcases hx with rfl | ht
      · exact ⟨by simp, c, by simp, h⟩
      · exact tail ht
    · exact tail (by simpa [riseLetters,h] using hx)

private theorem riseLetters_nodup {a : Nat} {w : List Nat} (h : AvoidsABA (a::w)) :
    (riseLetters a w).Nodup := by
  induction w generalizing a with
  | nil => simp [riseLetters]
  | cons c w ih =>
    have htail := ih (h.sublist ((List.Sublist.refl (c::w)).cons a))
    by_cases hac : a < c
    · simp only [riseLetters, if_pos hac, List.nodup_cons]
      refine ⟨?_, htail⟩
      intro ha
      rcases List.mem_cons.mp (riseLetters_witness ha).1 with he | hm
      · omega
      · exact h a c hac (((List.singleton_sublist.mpr hm).cons₂ c).cons₂ a)
    · simpa [riseLetters, hac] using htail

/-- Each ascent consumes a different label below the block maximum. -/
theorem block_ascents_le_lower_count {M : Nat} {w : List Nat}
    (h : AvoidsABA (M::w)) (hmax : ∀ x ∈ w, x ≤ M) :
    ascents (M::w) ≤ (w.toFinset.erase M).card := by
  change risesFrom M w ≤ _
  rw [← riseLetters_length, ← List.toFinset_card_of_nodup (riseLetters_nodup h)]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hm,y,hy,hxy⟩ := riseLetters_witness (List.mem_toFinset.mp hx)
  have hyM : y ≤ M := by
    rcases List.mem_cons.mp hy with he | he
    · omega
    · exact hmax y he
  have hxM : x ≠ M := by omega
  exact Finset.mem_erase.mpr ⟨hxM, List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hxM)⟩

/-- Unseen labels smaller than the current record; 0 and 1 have been sealed. -/
def smallerAvailable (M : Nat) (used : Finset Nat) : Finset Nat := Finset.Ico 2 M \ used

/-- The labels strictly between the two records are exactly the new available labels. -/
theorem smallerAvailable_record {M j : Nat} {used chosen : Finset Nat}
    (hM : 2 ≤ M) (hu : ∀ x ∈ used, x < M) (hc : chosen ⊆ smallerAvailable M used) :
    smallerAvailable (M+j) (insert M (used ∪ chosen)) =
      (smallerAvailable M used \ chosen) ∪ Finset.Ico (M+1) (M+j) := by
  ext x
  have hu' : x ∈ used → x < M := hu x
  have hc' : x ∈ chosen → x < M := fun h =>
    (Finset.mem_Ico.mp (Finset.mem_sdiff.mp (hc h)).1).2
  simp only [smallerAvailable, Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_insert,
    Finset.mem_union]
  by_cases hm : x ∈ used <;> by_cases hn : x ∈ chosen <;> simp [hm,hn] at * <;> omega

theorem smallerAvailable_record_card {M j : Nat} {used chosen : Finset Nat}
    (hM : 2 ≤ M) (hu : ∀ x ∈ used, x < M) (hc : chosen ⊆ smallerAvailable M used) :
    (smallerAvailable (M+j) (insert M (used ∪ chosen))).card =
      (smallerAvailable M used).card - chosen.card + (j-1) := by
  have hd : Disjoint (smallerAvailable M used \ chosen) (Finset.Ico (M+1) (M+j)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hg
    have h₁ := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1).2
    have h₂ := (Finset.mem_Ico.mp hg).1
    omega
  rw [smallerAvailable_record hM hu hc, Finset.card_union_of_disjoint hd,
    Finset.card_sdiff_of_subset hc, Nat.card_Ico]
  omega

theorem block_choice_count (M : Nat) (used : Finset Nat) (d : Nat) :
    ((smallerAvailable M used).powersetCard d).card = (smallerAvailable M used).card.choose d :=
  Finset.card_powersetCard _ _

end Ascent
