import Patterns.Words
import Patterns.CutoffTilings
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter Topology

namespace Patterns
/-- For fixed shift and degree the leading coefficient of the binomial term is
the reciprocal factorial. The induction is the adjacent-binomial identity. -/
private theorem shifted_choose_leading (m k : ℕ) :
    Tendsto (fun n : ℕ => ((n-m).choose k : ℝ) / (n : ℝ)^k)
      atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfactor : Tendsto (fun n : ℕ => 1 - ((m : ℝ) + k) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat ((m : ℝ) + k))
    have heq : 1 / (k.factorial : ℝ) * 1 / ((k : ℝ) + 1) =
        1 / ((k+1).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    rw [← heq]
    apply ((ih.mul hfactor).div_const ((k : ℝ) + 1)).congr'
    filter_upwards [eventually_ge_atTop (m+k+1)] with n hn
    have hx : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hy : (k : ℝ) + 1 ≠ 0 := by positivity
    have hchoose : (((n-m).choose (k+1) : ℕ) : ℝ) * ((k : ℝ)+1) =
        ((n-m).choose k : ℝ) * ((n : ℝ) - m - k) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (n-m) k)
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub (show k ≤ n-m by omega), Nat.cast_sub (show m ≤ n by omega)] using h
    change ((n-m).choose k : ℝ) / (n : ℝ)^k * (1 - ((m : ℝ)+k)/(n : ℝ)) /
      ((k : ℝ)+1) = ((n-m).choose (k+1) : ℝ) / (n : ℝ)^(k+1)
    rw [pow_succ]
    field_simp [hx, hy]
    nlinarith only [hchoose]

/-- Cassini's determinant changes sign at each Fibonacci recurrence step. -/
private theorem fib_cassini_real (t : ℕ) :
    (Nat.fib t : ℝ) * Nat.fib (t+2) - (Nat.fib (t+1) : ℝ)^2 = -(-1 : ℝ)^t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have f : (Nat.fib (t+2) : ℝ) = Nat.fib t + (Nat.fib (t+1) : ℝ) := by
      exact_mod_cast (Nat.fib_add_two (n := t))
    have g : (Nat.fib (t+1+2) : ℝ) = Nat.fib (t+1) + (Nat.fib (t+2) : ℝ) := by
      exact_mod_cast (Nat.fib_add_two (n := t+1))
    change (Nat.fib (t+1) : ℝ) * Nat.fib (t+1+2) - (Nat.fib (t+2) : ℝ)^2 = _
    rw [g, f, pow_succ (-1 : ℝ) t]
    rw [f] at ih
    linarith only [ih]

private theorem normalized_ratio (a b c x : ℝ) (q : ℕ) (hx : x ≠ 0) :
    (a/x^q) * (c/x^(q+2)) / (b/x^(q+1))^2 = a*c / b^2 := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [pow_succ, hx, hb]
    ring

private theorem simplify_odd_limit (a b c t u : ℝ) (hb : b ≠ 0)
    (ht : 0 < t) (hu : 0 < u) (hCassini : a*c=b^2+1) :
    (t+1)*(1 - (a/u)*(c/((t+1)*(t*u))) / (b/(t*u))^2) = 1-t/b^2 := by
  have ht' : t+1 ≠ 0 := by positivity
  calc
    _ = t+1-t*(a*c)/b^2 := by field_simp [hb, ht.ne', hu.ne', ht']
    _ = _ := by rw [hCassini]; field_simp [hb]; ring

private theorem truncate_tiling_row (n r k : ℕ) (hr : r ≤ n) :
    M n r k = ∑ m ∈ Finset.range (r+1), T r m * (n-m).choose k := by
  unfold M
  rw [show n+1=r+1+(n-r) by omega, Finset.sum_range_add]
  simp [T, show ∀ i, ¬ r+1+i ≤ r by omega]

/-- The leading coefficient for the literal word counts, obtained by taking
the limit term by term in the finite tiling row. -/
theorem wordCount_fixedColumn_leading (k : ℕ) :
    Tendsto (fun n : ℕ => (wordCount n k : ℝ) / (n : ℝ)^k)
      atTop (𝓝 ((Nat.fib (k+3) : ℝ) / (k.factorial : ℝ))) := by
  let row := Finset.range (k+2+1)
  have hs : (∑ m ∈ row, (T (k+2) m : ℝ)) = (Nat.fib (k+3) : ℝ) := by
    exact_mod_cast sum_tilingRow (k+2)
  have hw : (∑ m ∈ row, (T (k+2) m : ℝ) * (1 / (k.factorial : ℝ))) =
      (Nat.fib (k+3) : ℝ) / (k.factorial : ℝ) := by
    rw [← Finset.sum_mul, hs]; ring
  rw [← hw]
  have hsum := tendsto_finset_sum row fun m _ =>
    (shifted_choose_leading m k).const_mul (T (k+2) m : ℝ)
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop (k+2)] with n hn
  rw [wordCount_eq_M n k (by omega), truncate_tiling_row n (k+2) k hn, Nat.cast_sum]
  simp only [Nat.cast_mul, div_eq_mul_inv, ← mul_assoc]
  exact (Finset.sum_mul _ _ _).symm

/-- At every positive odd column, the scaled gap of the literal word counts
tends to the strict lower bound for that column. -/
theorem wordCount_odd_gap_tendsto (k : ℕ) (hodd : k % 2 = 1) :
    Tendsto (fun n : ℕ => ((k : ℝ) + 1) *
      (1 - (wordCount n (k-1) : ℝ) * (wordCount n (k+1) : ℝ) / (wordCount n k : ℝ)^2))
      atTop (𝓝 (1 - (k : ℝ) / (Nat.fib (k+3) : ℝ)^2)) := by
  obtain ⟨q, rfl⟩ : ∃ q, k=q+1 := ⟨k-1, by omega⟩
  let a : ℝ := Nat.fib (q+3)
  let b : ℝ := Nat.fib (q+4)
  let c : ℝ := Nat.fib (q+5)
  let t : ℝ := (q : ℝ)+1
  let u : ℝ := q.factorial
  have hb : b ≠ 0 := by
    dsimp [b]
    exact_mod_cast (Nat.fib_eq_zero.not.mpr (by omega : q+4 ≠ 0))
  have ht : 0 < t := by dsimp [t]; positivity
  have hu : 0 < u := by dsimp [u]; exact_mod_cast Nat.factorial_pos q
  have hsign : (-1 : ℝ)^(q+3) = -1 := by
    apply Odd.neg_one_pow
    exact Nat.odd_iff.mpr (by omega)
  have hcass : a*c = b^2+1 := by
    have h := fib_cassini_real (q+3)
    rw [hsign] at h
    dsimp [a,b,c]
    linarith only [h]
  have h₀ := wordCount_fixedColumn_leading q
  have h₁ := wordCount_fixedColumn_leading (q+1)
  have h₂ := wordCount_fixedColumn_leading (q+2)
  change Tendsto _ _ (𝓝 (a/u)) at h₀
  have hfac₁ : ((q+1).factorial : ℝ) = t*u := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hfac₂ : ((q+2).factorial : ℝ) = (t+1)*(t*u) := by
    rw [Nat.factorial_succ, Nat.cast_mul, hfac₁]; push_cast; rfl
  rw [hfac₁] at h₁
  rw [hfac₂] at h₂
  change Tendsto _ _ (𝓝 (b/(t*u))) at h₁
  change Tendsto _ _ (𝓝 (c/((t+1)*(t*u)))) at h₂
  have hdiv := (h₀.mul h₂).div (h₁.pow 2) (pow_ne_zero 2 (div_ne_zero hb (mul_ne_zero ht.ne' hu.ne')))
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).const_mul (t+1)
  rw [simplify_odd_limit a b c t u hb ht hu hcass] at hlim
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_one_sub_one]
  change Tendsto _ _ (𝓝 (1 - t/b^2))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hx : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  change (t+1)*(1-(((wordCount n q : ℝ)/(n : ℝ)^q) *
      ((wordCount n (q+2) : ℝ)/(n : ℝ)^(q+2)) /
      ((wordCount n (q+1) : ℝ)/(n : ℝ)^(q+1))^2)) = _
  rw [normalized_ratio _ _ _ _ _ hx]

end Patterns
