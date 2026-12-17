import Patterns.StripFloor

/-! Complete classification of all strict failures, including padded zeros. -/

noncomputable section
namespace Patterns.Weighted.Family

variable (w : Family)

theorem all_third (hp : 2 ≤ w.a+w.b) (n k : ℕ) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hi : 0 < w.words n k) : (1:ℝ)/3 < w.gap false n k := by
  rw [show (1:ℝ)/3=common 2 1 by norm_num [common]]
  exact w.all_common 2 (by decide) hp 1 w.hz' n k hn hk hi

theorem all_reversal_iff (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    w.words n k^2 < w.words n (k-1)*w.words n (k+1) ↔
    w.a+w.b=1 ∧ k=1 ∧ w.base=true ∧ w.start=true ∧ 1/2 < w.z ∧ firstViolation w.z ≤ n := by
  rcases w.hp.eq_or_lt with hh|hh
  · simpa only [hh.symm,true_and] using w.weighted_three_reversal_iff hh.symm n k hn hk
  have he : w.a+w.b ≠ 1 := ne_of_gt hh
  simp only [he,false_and,iff_false,not_lt]
  have hs := LongRow.words_support w hh n k hn
  by_cases hi : 0 < w.words n k
  · have hv := lt_trans (by norm_num : (0:ℝ) < 1/3) (w.all_third hh n k hn hk hi)
    simp only [gap,Bool.false_eq_true,if_false,
      mul_pos_iff_of_pos_left (by positivity : (0:ℝ) < k+1),
      sub_pos,div_lt_one (sq_pos_of_pos hi)] at hv
    exact hv.le
  have ht := LongRow.words_support w hh n (k+1) hn
  have h : w.words n (k+1) = 0 := le_antisymm (le_of_not_gt
    fun h' => hi (hs.2.mpr (by have := ht.2.mp h'; omega))) ht.1
  rw [h,mul_zero]
  exact sq_nonneg _

theorem all_row_iff (n : ℕ) (hn : 1 ≤ n) :
    (∀ k : ℕ, 1 ≤ k → w.words n (k-1)*w.words n (k+1) ≤ w.words n k^2) ↔
    (w.a+w.b=1 → w.base=true → w.start=true → 1/2 < w.z → n < firstViolation w.z) := by
  constructor
  · intro hr hp hb hs hz
    by_contra! ht
    exact ((w.all_reversal_iff n 1 hn le_rfl).mpr
      ⟨hp,rfl,hb,hs,hz,ht⟩).not_ge (hr 1 le_rfl)
  · intro h k hk
    by_contra! hr
    obtain ⟨hp,_,hb,hs,hz,ht⟩ := (w.all_reversal_iff n k hn hk).mp hr
    exact (h hp hb hs hz).not_ge ht

end Patterns.Weighted.Family
