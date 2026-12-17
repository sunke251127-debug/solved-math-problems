import Patterns.ThresholdMinimum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp

/-! Infinitely many switches on a bounded weight interval. -/

noncomputable section
namespace Patterns.Weighted.Threshold

variable {Z : ℝ} {m : ℕ}

private theorem top : 0 < step 277 (9/2) := by
  norm_num [step, numerator, left, center, right]

private theorem above (hm : 277 ≤ m) : 0 < step m (9/2) := by
  rcases eq_or_lt_of_le hm with h|h
  · subst m
    norm_num
    exact top
  · exact step_length (by norm_num : (0 : ℝ) ≤ 277)
      (by exact_mod_cast h : (277 : ℝ) < m) (by norm_num) le_rfl top.le

/-- Each length pair from (283,284) onward has exactly one weight of equality. -/
theorem switch_exists_unique (hm : 277 ≤ m) :
    ∃! z : ℝ, (22/5 < z ∧ z < 9/2) ∧ step m z = 0 := by
  have h0 := quartic_nonpos (Nat.cast_nonneg (α := ℝ) m) (le_refl (22/5))
    (by norm_num) (by norm_num [quartic])
  have h1 := above hm
  have hc : Continuous (fun z => step m z) := by
    unfold step numerator left center right
    fun_prop
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc (by norm_num : (22/5 : ℝ) ≤ 9/2)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Icc (step m (22/5)) (step m (9/2)) from
      ⟨h0.le, h1.le⟩)
  change step m z = 0 at he
  have hl : 22/5 < z := lt_of_le_of_ne hz.1 fun e => h0.ne (by rw [e, he])
  have hr : z < 9/2 := lt_of_le_of_ne hz.2 fun e => h1.ne' (by rw [← e, he])
  refine ⟨z, ⟨⟨hl,hr⟩,he⟩, ?_⟩
  rintro t ⟨⟨ha,hb⟩,ht⟩
  rcases lt_trichotomy t z with h|h|h
  · exact (he.not_gt (step_weight (by positivity) ha.le h hr.le ht.ge)).elim
  · exact h
  · exact (ht.not_gt (step_weight (by positivity) hl.le h hb.le he.ge)).elim

/-- Every n >= 283 wins throughout a nonempty open interval. -/
theorem winning_interval {j : ℕ} (hj : 276 ≤ j) :
    ∃ a b : ℝ, 22/5 < a ∧ a < b ∧ b ≤ 9/2 ∧
      ∀ z : ℝ, a < z → z < b → step j z < 0 ∧ 0 < step (j+1 : ℕ) z := by
  obtain ⟨a,⟨⟨al,ar⟩,ha⟩,_⟩ := switch_exists_unique (m := j+1) (by omega)
  have win : ∃ b : ℝ, a < b ∧ b ≤ 9/2 ∧ step j b ≤ 0 := by
    rcases eq_or_lt_of_le hj with e|e
    · subst j
      exact ⟨9/2,ar,le_rfl,by norm_num [step, numerator, left, center, right]⟩
    obtain ⟨b,⟨⟨bl,br⟩,hb⟩,_⟩ := switch_exists_unique (m := j) (by omega)
    have ht := step_length (Nat.cast_nonneg (α := ℝ) j)
      (by exact_mod_cast Nat.lt_succ_self j : (j : ℝ) < ↑(j+1 : ℕ)) bl.le br.le hb.ge
    refine ⟨b,?_,br.le,hb.le⟩
    rcases lt_trichotomy a b with h|h|h
    · exact h
    · exact (ht.ne' (by rw [← h, ha])).elim
    · exact (ha.not_gt (step_weight (by positivity) bl.le h ar.le ht.le)).elim
  obtain ⟨b,hab,hb,hc⟩ := win
  refine ⟨a,b,al,hab,hb,fun z h1 h2 => ⟨?_,?_⟩⟩
  · exact lt_of_not_ge fun h => hc.not_gt
      (step_weight (by positivity) (al.trans h1).le h2 hb h)
  · exact step_weight (by positivity) al.le h1 (h2.le.trans hb) ha.ge

/-- Literal counts, any positive supported word length, the two splits 100 and 110. -/
theorem words_winning_interval {n : ℕ} (hn : 283 ≤ n) :
    ∃ a b : ℝ, 22/5 < a ∧ a < b ∧ b ≤ 9/2 ∧
      ∀ {U : ℝ} (w : Family U), w.base = true → w.start = true → w.a+w.b = 1 →
      a < w.z → w.z < b → 0 < w.words n 3 ∧
      ∀ i, 0 < w.words i 3 → i ≠ n → w.gap false n 3 < w.gap false i 3 := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+7 := ⟨n-7, by omega⟩
  obtain ⟨a,b,al,ab,br,win⟩ := winning_interval (j := j) (by omega)
  refine ⟨a,b,al,ab,br,?_⟩
  intro U w hb hu hp hz ht
  exact words_unique w hb hu hp (al.trans hz).le (ht.le.trans br) (win w.z hz ht).1 (win w.z hz ht).2

set_option maxHeartbeats 1000000 in
theorem large_integer (w : Family Z)
    (hb : w.base = true) (hu : w.start = true) (hp : w.a+w.b = 1)
    (hz : w.z = 441343602383812 / 100000000000000) :
    0 < w.words 3534123909962772 3 ∧
    ∀ n, 0 < w.words n 3 → n ≠ 3534123909962772 →
      w.gap false 3534123909962772 3 < w.gap false n 3 := by
  apply words_unique w (j := 3534123909962765) hb hu hp
  all_goals rw [hz]
  all_goals norm_num [step, numerator, left, center, right]

end Patterns.Weighted.Threshold
