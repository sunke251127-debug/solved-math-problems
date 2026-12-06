import Ascent.RecordCount
import Ascent.Continuations

namespace Ascent

/-- Before the first strict record above one, the only statistics are the
    current number of ascents and the last binary letter. -/
noncomputable def binaryCount : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | k+1,r,l => binaryCount k r 0 + binaryCount k (r + if l < 1 then 1 else 0) 1 +
      ∑ i ∈ Finset.range r, (recordWords k i (r-i)).card

private theorem binary_blocked {p : List Nat} (hb : ∀ x ∈ p, x ≤ 1) : blocked p = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨a,b,c,hab,hbc,hs,_⟩ := mem_blocked.mp hx
  have := hb c (hs.subset (by simp))
  omega

private theorem binary_record (k : Nat) (p : List Nat) (i : Nat)
    (ha : AscentWord (0::p)) (hb : ∀ x ∈ 0::p, x ≤ 1) (hi : i < ascents (0::p)) :
    continuations k (encode ((0::p) ++ [i+2])) =
      (recordWords k i (ascents (0::p)-i)).card := by
  let w := 0::p
  have hne : w ≠ [] := by simp [w]
  have hx : i+2 ≤ cap w := by simp [cap,hne,w]; omega
  have ha' : AscentWord (w++[i+2]) := .snoc ha hx
  have hm : ∀ x ∈ w, x < i+2 := fun x h => by have := hb x h; omega
  have hf : Avoids w := avoids_of_binary hb
  have hf' : Avoids (w++[i+2]) := by
    apply ((mem_choices_iff hf).mp ?_).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hx),by
      rw [show blocked w = ∅ from binary_blocked hb]; simp⟩
  have hone : 1 ∈ p := by
    by_contra h
    have hz : ∀ x ∈ p, x = 0 := by
      intro x hx'
      have hh := hb x (by simp [hx'])
      by_contra hg
      exact h ((show x = 1 by omega) ▸ hx')
    have H (s : List Nat) (hs : ∀ x ∈ s, x = 0) : risesFrom 0 s = 0 := by
      induction s with
      | nil => rfl
      | cons x t ih =>
        have hh := hs x (by simp)
        subst x
        simp [risesFrom, ih (fun y hy => hs y (by simp [hy]))]
    have hzero : ascents (0::p) = 0 := H p hz
    omega
  have hl : w.getLastD 0 < i+2 := by
    have : w.getLastD 0 ≤ 1 := hb _ (by simp [w,List.getLastD])
    omega
  have hcap : cap (w++[i+2]) = (i+2)+(ascents w-i) := by
    simp only [cap, List.append_eq_nil_iff, List.cons_ne_nil, and_false,if_false,
      ascents_append_singleton _ _ hne,if_pos hl]
    change i < ascents w at hi
    omega
  have hsmall : smallerAvailable (i+2) w.toFinset = Finset.Ico 2 (i+2) := by
    ext x
    simp only [smallerAvailable, Finset.mem_sdiff,Finset.mem_Ico,List.mem_toFinset]
    constructor
    · exact And.left
    · rintro ⟨hlo,hhi⟩
      exact ⟨⟨hlo,hhi⟩,fun h => by have := hb x h; omega⟩
  have H := actual_record_count hone hm hf ha' hcap k
  have hbwidth : (smallerAvailable (i+2) (0::p).toFinset).card = i := by
    change (smallerAvailable _ w.toFinset).card = i
    rw [hsmall,Nat.card_Ico]
    omega
  rw [hbwidth] at H
  rw [continuations_card _ _ ha' hf']
  simpa only [List.append_assoc,List.singleton_append,w] using H

theorem binaryCount_correct (k : Nat) (p : List Nat) (ha : AscentWord (0::p))
    (hb : ∀ x ∈ 0::p, x ≤ 1) :
    continuations k (encode (0::p)) = binaryCount k (ascents (0::p)) ((0::p).getLastD 0) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    let w := 0::p
    have hne : w ≠ [] := by simp [w]
    have hchoices : choices w = Finset.range (2+ascents w) := by
      simp [choices,binary_blocked hb,cap,hne,w,Nat.add_comm,Nat.add_left_comm]
    have hlo (x : Nat) (hx : x ≤ 1) : continuations k (encode (w++[x])) =
        binaryCount k (ascents w + if w.getLastD 0 < x then 1 else 0) x := by
      have ha' : AscentWord (w++[x]) := .snoc ha (by simp [cap,hne]; omega)
      have hb' : ∀ y ∈ w++[x], y ≤ 1 := by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hb y hy
        · simpa [List.mem_singleton.mp hy] using hx
      have H := ih (p++[x]) ha' hb'
      change continuations k (encode (w++[x])) = binaryCount k (ascents (w++[x]))
        ((w++[x]).getLastD 0) at H
      simpa [ascents_append_singleton w x hne] using H
    change continuations (k+1) (encode w) = binaryCount (k+1) (ascents w) (w.getLastD 0)
    simp only [continuations,encode_choices,← encode_snoc,hchoices,Finset.sum_range_add,binaryCount]
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
    simp only [zero_add,hlo 0 (by decide),hlo 1 (by decide),Nat.not_lt_zero,if_false,add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simpa [w,Nat.add_comm 2 i] using binary_record k p i ha hb (Finset.mem_range.mp hi)

/-- The complete, two-phase record recurrence counts the original class. -/
theorem count_by_records (n : Nat) : A (n+1) = binaryCount n 0 0 := by
  have h := binaryCount_correct n [] (AscentWord.snoc AscentWord.nil (x := 0) (by decide)) (by simp)
  have he : choices [] = {0} := by decide
  simpa [exact_count,continuations,encode_choices,he,← encode_snoc,ascents,risesFrom] using
    (show A (n+1) = binaryCount n (ascents [0]) ([0].getLastD 0) by
      rw [exact_count,continuations,encode_choices,he,Finset.sum_singleton,← encode_snoc]
      exact h)

end Ascent
