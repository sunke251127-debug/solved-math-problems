import Patterns.CutoffConstant

/-! Constants for the pairs of consecutive factors 10 and 0^a 1^b.
The parameter p is a + b - 2. -/

namespace Patterns.TwoRun

/-- Total mass in column k. The value at p = 1 is Fibonacci, shifted by three. -/
def C (p : ℕ) : ℕ → ℕ
  | 0 => p + 1
  | 1 => p * (p + 1) + 1
  | k + 2 => p * C p (k + 1) + C p k

theorem C_pos (p k : ℕ) : 0 < C p k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [C]
    | 1 => simp [C]
    | j + 2 =>
      rw [C]
      exact Nat.add_pos_right _ (ih j (by omega))

theorem C_zero (k : ℕ) : C 0 k = 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | j + 2 => simp only [C, zero_mul, zero_add, ih j (by omega)]

theorem C_one (k : ℕ) : C 1 k = Nat.fib (k+3) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | j + 2 =>
      rw [C, one_mul, ih (j+1) (by omega), ih j (by omega),
        show j+2+3 = j+3+2 by omega, @Nat.fib_add_two (j+3),
        show j+1+3 = j+3+1 by omega, Nat.add_comm]

theorem C_double (p k : ℕ) (hp : 1 ≤ p) : 2 * C p k ≤ C p (k+2) := by
  have h : C p k ≤ C p (k+1) := by
    cases k with
    | zero =>
      rw [C, C]
      exact (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_add_right _ _)
    | succ k =>
      rw [show k.succ+1 = k+2 by rfl, C]
      exact (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_add_right _ _)
  have h' : C p k ≤ p * C p (k+1) := h.trans (Nat.le_mul_of_pos_left _ hp)
  rw [C, two_mul]
  exact Nat.add_le_add_right h' _

/-- Generalized Cassini identity, including the sign and the factor p. -/
theorem C_cassini (p k : ℕ) :
    (C p (k+1) : ℝ)^2 - C p k * (C p (k+2) : ℝ) = (-1 : ℝ)^(k+1) * p := by
  induction k with
  | zero => norm_num [C]; ring
  | succ k ih =>
    change (C p (k+2) : ℝ)^2 - C p (k+1) * (C p (k+3) : ℝ) = (-1 : ℝ)^(k+2) * p
    rw [show C p (k+3) = p * C p (k+2) + C p (k+1) by rw [C], pow_succ (-1 : ℝ) (k+1)]
    rw [C] at ih
    rw [C]
    push_cast at ih ⊢
    linarith only [ih]

/-- Closed expression for the limit in any positive column. -/
noncomputable def column (p k : ℕ) : ℝ :=
  1 + (-1 : ℝ)^k * p * k / (C p k : ℝ)^2

/-- The optimal-cutoff candidate uses the first retained odd column. -/
noncomputable def cutoff (p r : ℕ) : ℝ :=
  1 - (p : ℝ) * firstOddAtLeast r / (C p (firstOddAtLeast r) : ℝ)^2

theorem cutoff_one (r : ℕ) : cutoff 1 r = Patterns.cutoffConstant r := by
  simp [cutoff, C_one, Patterns.cutoffConstant, oddColumnConstant]

theorem column_firstOdd (p r : ℕ) : column p (firstOddAtLeast r) = cutoff p r := by
  have ho : Odd (firstOddAtLeast r) := Nat.odd_iff.mpr (firstOddAtLeast_odd r)
  unfold column cutoff
  rw [ho.neg_one_pow]
  ring

theorem odd_column_step (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (ho : k % 2 = 1) :
    column p k < column p (k+2) := by
  have h₁ : Odd k := Nat.odd_iff.mpr ho
  have h₂ : Odd (k+2) := Nat.odd_iff.mpr (by omega)
  have hC : 0 < (C p k : ℝ) := by exact_mod_cast C_pos p k
  have hD : 0 < (C p (k+2) : ℝ) := by exact_mod_cast C_pos p (k+2)
  have hCD : 2 * (C p k : ℝ) ≤ C p (k+2) := by exact_mod_cast C_double p k hp
  have hpk : (p : ℝ) * ((k : ℝ)+2) < (p : ℝ) * (4*k) :=
    mul_lt_mul_of_pos_left (by exact_mod_cast (show k+2 < 4*k by omega))
      (by exact_mod_cast (show 0 < p by omega))
  have hdef : (p : ℝ) * ((k : ℝ) + 2) / (C p (k+2) : ℝ)^2 <
      (p : ℝ) * k / (C p k : ℝ)^2 := by
    apply (div_lt_div_iff₀ (sq_pos_of_pos hD) (sq_pos_of_pos hC)).2
    have hs := mul_self_le_mul_self (by positivity : 0 ≤ 2 * (C p k : ℝ)) hCD
    refine (mul_lt_mul_of_pos_right hpk (sq_pos_of_pos hC)).trans_le ?_
    nlinarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (p : ℝ) * k)]
  unfold column
  rw [h₁.neg_one_pow, h₂.neg_one_pow]
  push_cast
  simp only [neg_mul, one_mul, neg_div]
  exact add_lt_add_of_le_of_lt le_rfl (neg_lt_neg hdef)

/-- The least limit in the whole tail, including even columns. -/
theorem cutoff_le_column (p r k : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) :
    cutoff p r ≤ column p k := by
  by_cases hp : p = 0
  · simp [hp, column, cutoff]
  by_cases ho : k % 2 = 1
  · rw [← column_firstOdd]
    exact odd_sequence_minimum_on_cutoff (column p)
      (fun i hi hoi => (odd_column_step p i (by omega) hi hoi).le) r hr k hrk ho
  · have he : Even k := Nat.even_iff.mpr (by omega)
    unfold cutoff column
    rw [he.neg_one_pow]
    exact (sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by positivity))

end Patterns.TwoRun
