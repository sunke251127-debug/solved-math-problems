import Patterns.StripRows

/-! All exact zeros at supported positive scores and the condition for strict rows. -/

noncomputable section
namespace Patterns.Weighted.Family

variable (w : Family)

theorem all_lengths_iff :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → 0 < w.words n k →
      w.words n (k-1)*w.words n (k+1) < w.words n k^2) ↔
    (w.a+w.b=1 → w.base=true → w.start=true → w.z ≤ 1/2) := by
  rcases w.hp.eq_or_lt with hp|hp
  · simpa only [hp.symm, true_implies] using w.weighted_three_all_lengths_iff hp.symm
  refine iff_of_true ?_ (fun h => (hp.ne h.symm).elim)
  intro n k hn hk hi
  have hv := lt_trans (by norm_num : (0:ℝ) < 1/3) (w.all_third hp n k hn hk hi)
  simpa only [gap,Bool.false_eq_true,if_false,
    mul_pos_iff_of_pos_left (by positivity : (0:ℝ) < k+1),
    sub_pos,div_lt_one (sq_pos_of_pos hi)] using hv

theorem all_equality_iff (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hi : 0 < w.words n k) :
    w.words n k^2 = w.words n (k-1)*w.words n (k+1) ↔
    w.a+w.b=1 ∧ k=1 ∧ w.base=true ∧ w.start=true ∧ 9 ≤ n ∧ w.z=criticalWeight n := by
  constructor
  · intro he
    have hf : ¬ (w.a+w.b=1 → w.base=true → w.start=true → w.z ≤ 1/2) :=
      fun h => (w.all_lengths_iff.mpr h n k hn hk hi).ne he.symm
    push Not at hf
    obtain ⟨hp,hb,hs,_⟩ := hf
    have he' : k=1 := by
      by_contra h
      exact (w.weighted_three_tail hp n k hn (by omega) hi).ne he.symm
    subst k
    have ht : 4 ≤ n := by
      by_contra! h
      have h₂ := (w.weighted_three_first_counts hp hb hs n hn).2.2
      rw [Nat.choose_eq_zero_of_lt (by omega : n-2 < 3),
          Nat.choose_eq_zero_of_lt (by omega : n-1 < 3)] at h₂
      have hz : w.words n 2 = 0 := by simpa using h₂
      change w.words n 1^2 = w.words n 0 * w.words n 2 at he
      rw [hz,mul_zero] at he
      exact (sq_pos_of_pos hi).ne' he
    have heq := (w.weighted_three_first_sign hp hb hs n ht).2.1.mp (sub_eq_zero.mpr he)
    refine ⟨hp,rfl,hb,hs,?_,heq⟩
    by_contra! h
    have h₈ : 1 < criticalWeight 8 := by norm_num [criticalWeight]
    have hl : criticalWeight 8 ≤ criticalWeight n := by
      rcases (show n ≤ 8 by omega).eq_or_lt with he|he
      · rw [he]
      · exact (criticalWeight_strict n 8 ht he).le
    exact h₈.not_ge (hl.trans (heq.ge.trans w.hz'))
  · rintro ⟨hp,rfl,hb,hs,ht,heq⟩
    exact sub_eq_zero.mp ((w.weighted_three_first_sign hp hb hs n (by omega)).2.1.mpr heq)

end Patterns.Weighted.Family
