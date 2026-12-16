import Patterns.FirstBound
import Patterns.RunOriginal

/-! Remove the whole first column from the remaining original integer problem. -/

namespace Patterns.TwoRun

theorem first_column_bound (a b n : ℕ) (hn : 1 ≤ n)
    (hi : 0 < count (a+1) (b+1) n 1) :
    column (a+b) 1 < scaled (a+1) (b+1) n 1 := by
  by_cases hs : a+b ≤ 1
  · exact small_column_bound a b n 1 hs hn le_rfl hi
  let w : Weighted.Family := ⟨true,false,a,b,by omega,1,zero_le_one,le_rfl⟩
  have hw (k : ℕ) : w.words n k = (count (a+1) (b+1) n k : ℝ) :=
    weighted_unit _ _ _ _
  have hh := w.first_bound false n hn (by rw [hw]; exact_mod_cast hi)
  have he : Weighted.column w.model (w.correction false) 1 = column (a+b) 1 := by
    norm_num [Weighted.column,Weighted.gamma,Weighted.scale,Weighted.det,Weighted.mass,
      Weighted.Family.model,Weighted.Family.correction,w,column,C]
  rw [he] at hh
  simpa only [Weighted.Family.gap, Bool.false_eq_true, if_false,hw,scaled] using hh

theorem remaining_after_first_iff :
    (∀ a b n k : ℕ, 1 ≤ n → 1 ≤ k → 0 < count (a+1) (b+1) n k →
      column (a+b) k < scaled (a+1) (b+1) n k) ↔
    (∀ p n k : ℕ, 2 ≤ p → p+2 ≤ n → 2 ≤ k → 2*k+3 ≤ n →
      n ≤ 2*p*k*(k+1) →
      C p k ^ 2 * (k+1) * (coeff p n (k-1) * coeff p n (k+1)) <
        k * C p (k-1) * C p (k+1) * coeff p n k ^ 2) := by
  rw [remaining_middle_iff]
  constructor
  · exact fun h p n k hp hn hk hi ht => h p n k hp hn (by omega) hi ht
  · intro h p n k hp hn hk hi ht
    rcases hk.eq_or_lt with h1 | h2
    · subst k
      have hpos := (coeff_pos_iff p n 1 hp).mpr (by omega)
      have hh := first_column_bound p 0 n (by omega) (by rw [count_eq_coeff]; exact hpos)
      rw [scaled_eq_gap] at hh
      exact (gap_gt_iff p n 1 le_rfl hpos).mp hh
    · exact h p n k hp hn h2 hi ht

end Patterns.TwoRun
