import Patterns.TwoRunOptimal
import Patterns.TwoRunBinomial
import Patterns.TwoRunThree

namespace Patterns.TwoRun

private theorem mass_lower (p k : ℕ) (hp : 1 ≤ p) : 4*p*k ≤ C p k ^ 2 := by
  have h₀ : 4*p ≤ (p+1)^2 := by nlinarith [Nat.sub_add_cancel hp]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp
    | 1 =>
      rw [Nat.mul_one]
      apply h₀.trans
      exact Nat.pow_le_pow_left (by rw [C]; nlinarith) 2
    | 2 =>
      have hs := Nat.pow_le_pow_left (C_double p 0 hp) 2
      rw [show C p 0 = p+1 by rfl] at hs
      exact le_trans (by nlinarith) hs
    | j + 3 =>
      have hs := Nat.pow_le_pow_left (C_double p (j+1) hp) 2
      have h := ih (j+1) (by omega)
      exact le_trans (by nlinarith) hs

/-- Uniform ceiling for all fixed-column limits. -/
theorem column_le_five_fourths (p k : ℕ) : column p k ≤ 5/4 := by
  by_cases hp : p = 0
  · norm_num [column, hp]
  have h : 4*(p : ℝ)*k ≤ (C p k : ℝ)^2 := by exact_mod_cast mass_lower p k (by omega)
  have hC : 0 < (C p k : ℝ) := by exact_mod_cast C_pos p k
  unfold column
  by_cases he : k % 2 = 0
  · rw [(Nat.even_iff.mpr he).neg_one_pow, one_mul]
    have hd : (p : ℝ)*k/(C p k : ℝ)^2 ≤ 1/4 :=
      (div_le_div_iff₀ (sq_pos_of_pos hC) (by norm_num : (0 : ℝ) < 4)).mpr (by linarith)
    linarith
  · rw [(Nat.odd_iff.mpr (by omega : k%2 = 1)).neg_one_pow, neg_one_mul, neg_mul, neg_div]
    linarith [show 0 ≤ (p : ℝ)*k/(C p k : ℝ)^2 by positivity]

/-- The strict bound at every positive right endpoint, regardless of pattern length. -/
theorem last_column_bound (a b n k : ℕ) (hk : 1 ≤ k)
    (hz : count (a+1) (b+1) n (k+1) = 0) :
    column (a+b) k < scaled (a+1) (b+1) n k := by
  apply (column_le_five_fourths (a+b) k).trans_lt
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [scaled, hz, Nat.cast_zero, mul_zero, zero_div, sub_zero, mul_one]
  linarith

private theorem coeff_one (n k : ℕ) : coeff 1 n k = wordCount n k :=
  (count_eq_coeff 0 1 n k).symm.trans (count_one_two n k)

/-- Complete finite strict bound for the factors 01, 001 and 011. -/
theorem small_column_bound (a b n k : ℕ) (hp : a+b ≤ 1) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hi : 0 < count (a+1) (b+1) n k) :
    column (a+b) k < scaled (a+1) (b+1) n k := by
  rw [scaled_eq_gap]
  rw [count_eq_coeff] at hi
  by_cases he : a+b = 0
  · rw [he] at hi ⊢
    apply gap_zero_param_gt_column n k hk
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    rw [coeff_zero_param] at hi
    by_contra! h
    rw [Nat.choose_eq_zero_of_lt (by omega : m < k)] at hi
    omega
  · rw [show a+b = 1 by omega] at hi ⊢
    rw [coeff_one, wordCount_eq_M n k hn, diagonal_pos_iff] at hi
    simp only [gap, coeff_one]
    exact three_scaledGap_bound n k hn hk (by omega)

/-- Every finite value lies strictly above the cutoff constant for length two or three. -/
theorem small_cutoff_bound (a b r : ℕ) (hp : a+b ≤ 1) (hr : 1 ≤ r) (n k : ℕ)
    (hn : 1 ≤ n) (hrk : r ≤ k) (hi : 0 < count (a+1) (b+1) n k) :
    cutoff (a+b) r < scaled (a+1) (b+1) n k :=
  (cutoff_le_column _ _ _ hr hrk).trans_lt (small_column_bound a b n k hp hn (hr.trans hrk) hi)

/-- The exact infimum at every positive cutoff for 01, 001 and 011. -/
theorem small_cutoff_sInf (a b r : ℕ) (hp : a+b ≤ 1) (hr : 1 ≤ r) :
    sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ r ≤ k ∧ 0 < count (a+1) (b+1) n k ∧
      x = scaled (a+1) (b+1) n k} = cutoff (a+b) r := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨n, _, hn, hi, _⟩ :=
      larger_fails a b r hr (cutoff (a+b) r + 1) (lt_add_one _) 1
    exact ⟨_, n, firstOddAtLeast r, hn, le_firstOddAtLeast r, hi, rfl⟩
  · rintro x ⟨n, k, hn, hrk, hi, rfl⟩
    exact (small_cutoff_bound a b r hp hr n k hn hrk hi).le
  · intro c hc
    obtain ⟨n, _, hn, hi, hl⟩ := larger_fails a b r hr c hc 1
    exact ⟨_, ⟨n, firstOddAtLeast r, hn, le_firstOddAtLeast r, hi, rfl⟩, hl⟩

end Patterns.TwoRun
