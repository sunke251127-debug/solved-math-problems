import Ascent.Count

namespace Ascent

theorem ascents_le_snoc (p : List Nat) (x : Nat) :
    ascents p ≤ ascents (p ++ [x]) := by
  by_cases h : p = []
  · simp [h, ascents, risesFrom]
  · rw [ascents_append_singleton _ _ h]
    omega

theorem AscentWord.bound_all {w : List Nat} (hw : AscentWord w) :
    ∀ x ∈ w, x ≤ ascents w + 1 := by
  induction hw with
  | nil => simp
  | @snoc p y hp hy ih =>
    intro x hx
    have hm := ascents_le_snoc p y
    have hc : cap p ≤ ascents p + 1 := by unfold cap; split <;> omega
    rcases List.mem_append.mp hx with h | h
    · exact (ih _ h).trans (by omega)
    · simp only [List.mem_singleton] at h
      omega

theorem distinct_le_ascents (w : List Nat) (h : AscentWord w) :
    w.toFinset.card ≤ ascents w + 2 := by
  have hs : w.toFinset ⊆ Finset.range (ascents w + 2) := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h.bound_all x (by simpa using hx)))
  simpa using Finset.card_le_card hs

theorem avoids_repeat {p : List Nat} {x : Nat} (h : Avoids (p ++ [x])) :
    Avoids ((p ++ [x]) ++ [x]) := by
  refine avoids_snoc_iff.mpr ⟨h,?_⟩
  intro a b c hab hbc hs
  rcases (sublist_snoc_iff (p := [a,b])).mp hs with hold | ⟨he,_⟩
  · exact (avoids_snoc_iff.mp h).2 a b c hab hbc hold
  · omega

def padded (w : List Nat) := w ++ [w.getLastD 0]

theorem padded_mem {w : List Nat} {n : Nat} (hw : w ∈ words n) :
    padded w ∈ words (n+1) := by
  obtain ⟨hl, ha, hv⟩ := mem_words_iff.mp hw
  apply mem_words_iff.mpr
  refine ⟨by simp [padded,hl], ?_, ?_⟩
  · apply AscentWord.snoc ha
    cases w with
    | nil => decide
    | cons a s =>
      simp only [cap, List.cons_ne_nil, if_false]
      exact ha.bound_all _ (by simp [List.getLastD])
  · induction w using List.reverseRecOn with
    | nil => simp [padded, Avoids]
    | append_singleton p x _ =>
      simpa [padded] using avoids_repeat hv

theorem A_mono : Monotone A := by
  apply monotone_nat_of_le_succ
  intro n
  apply Finset.card_le_card_of_injOn padded
  · exact fun _ h => padded_mem h
  · exact fun u _ v _ h => List.append_inj_left' h rfl

end Ascent
