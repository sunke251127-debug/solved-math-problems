import Patterns.TwoRunLimit

namespace Patterns.TwoRun

private theorem weights_zero_param (k : ℕ) : weights 0 k = [0] := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | j + 2 =>
      rw [weights, ih j (by omega)]
      rfl

/-- The length-two case counts changes of bit along the word. -/
theorem coeff_zero_param (n k : ℕ) : coeff 0 (n+1) k = n.choose k := by
  simp [coeff, weights_zero_param]

private theorem binomial_algebra (a b c t u : ℝ) (hb : b ≠ 0) (hu : 0 ≤ u)
    (hl : b*t = a*(u+1)) (hr : c*(t+1) = b*u) :
    (t+1) * (1-a*c/b^2) = 1 + t/(u+1) := by
  have h : a*c*(t+1)*(u+1) = b^2*t*u := by
    calc
      _ = (a*(u+1)) * (c*(t+1)) := by ring
      _ = b^2*t*u := by rw [← hl, hr]; ring
  field_simp [hb, show u+1 ≠ 0 by positivity]
  linarith only [h]

/-- Exact gap at positive columns of the binomial row, including its last entry. -/
theorem gap_zero_param (n k : ℕ) (hk : 1 ≤ k) (hn : k < n) :
    gap 0 n k = 1 + (k : ℝ) / ((n-k : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have hkm : k ≤ m := by omega
  have hl := Nat.choose_succ_right_eq m (k-1)
  rw [show k-1+1 = k by omega, show m-(k-1) = m-k+1 by omega] at hl
  rw [gap, coeff_zero_param, coeff_zero_param, coeff_zero_param,
    show m+1-k = m-k+1 by omega, Nat.cast_add, Nat.cast_one]
  exact binomial_algebra _ _ _ _ _ (by exact_mod_cast (Nat.choose_pos hkm).ne')
    (by positivity) (by exact_mod_cast hl) (by exact_mod_cast Nat.choose_succ_right_eq m k)

/-- Every finite positive column strictly exceeds its limiting value at p=0. -/
theorem gap_zero_param_gt_column (n k : ℕ) (hk : 1 ≤ k) (hn : k < n) :
    column 0 k < gap 0 n k := by
  have h : 0 < n-k := by omega
  have ht : 0 < k := by omega
  rw [gap_zero_param n k hk hn]
  simp only [column, Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
  exact lt_add_of_pos_right _ (by positivity)

end Patterns.TwoRun
