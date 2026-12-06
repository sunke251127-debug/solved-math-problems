import Ascent.Padding
import Mathlib.Order.Interval.Finset.Nat

namespace Ascent

theorem blocked_mono_append (p s : List Nat) : blocked p ⊆ blocked (p ++ s) := by
  intro x hx
  obtain ⟨a,b,c,hab,hbc,hsub,he⟩ := mem_blocked.mp hx
  exact mem_blocked.mpr ⟨a,b,c,hab,hbc,hsub.trans (List.sublist_append_left _ _),he⟩

theorem cap_snoc_le (w : List Nat) (x : Nat) : cap (w ++ [x]) ≤ cap w + 1 := by
  by_cases hw : w = []
  · simp [hw,cap,ascents,risesFrom]
  · simp [cap,hw,ascents_append_singleton w x hw]
    split <;> omega

theorem cap_append_le (p s : List Nat) : cap (p ++ s) ≤ cap p + s.length := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s x ih =>
    have h := cap_snoc_le (p ++ s) x
    rw [← List.append_assoc]
    simp only [List.length_append,List.length_singleton]
    omega

/-- Before the next L letters only the old choices and at most L new,
    consecutive upper values can appear. -/
theorem choices_append_subset (p s : List Nat) :
    choices (p ++ s) ⊆ choices p ∪ Finset.Ioc (cap p) (cap p + s.length) := by
  intro x hx
  obtain ⟨hb,hd⟩ := Finset.mem_sdiff.mp hx
  have hnew : x ≤ cap (p++s) := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  by_cases hl : x ≤ cap p
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_range.mpr (by omega), fun h => hd (blocked_mono_append p s h)⟩)
  · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨by omega,hnew.trans (cap_append_le _ _)⟩)

theorem width_snoc {p : List Nat} {x y : Nat} (hx : 0 < x)
    (pair : [0,x].Sublist (p ++ [x])) (ha : AscentWord (p++[x]))
    (hav : Avoids (p++[x])) :
    (choices ((p++[x])++[y])).card ≤ (choices (p++[x])).card := by
  let w := p ++ [x]
  have hw : w ≠ [] := by simp [w]
  have hold : x ∈ choices w := by
    apply (mem_choices_iff hav).mpr
    exact ⟨by simpa [cap,hw] using ha.bound_all x (by simp), avoids_repeat hav⟩
  by_cases hr : x < y
  · have banned : x ∈ blocked (w++[y]) := by
      exact mem_blocked.mpr ⟨0,x,y,hx,hr,pair.append (List.Sublist.refl [y]),Or.inr rfl⟩
    have sub : choices (w++[y]) ⊆ insert (cap w + 1) ((choices w).erase x) := by
      intro z hz
      obtain ⟨hb,hd⟩ := Finset.mem_sdiff.mp hz
      have ht := Finset.mem_range.mp hb
      have hu := cap_snoc_le w y
      by_cases high : z = cap w + 1
      · simp [high]
      · apply Finset.mem_insert_of_mem
        refine Finset.mem_erase.mpr ⟨fun he => hd (he ▸ banned),?_⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega),
          fun h => hd (blocked_mono_append w [y] h)⟩
    have h := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_erase_add_one hold] at h
    exact h
  · have hc : cap (w++[y]) = cap w := by
      have hd : w.getLastD 0 = x := by simp [w]
      simp only [cap, List.append_eq_nil_iff, List.cons_ne_nil, and_false, if_false, hw]
      rw [ascents_append_singleton _ _ hw, hd, if_neg hr, Nat.add_zero]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hb,hd⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨hc ▸ hb,fun h => hd (blocked_mono_append w [y] h)⟩

end Ascent
