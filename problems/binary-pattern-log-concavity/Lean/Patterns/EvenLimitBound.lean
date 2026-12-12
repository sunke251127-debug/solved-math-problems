import Patterns.CutoffConstant
import Patterns.CutoffTilings

namespace Patterns

open Finset

/-- Compare adjacent binomial ratios over the naturals. -/
private theorem even_choose_step (n k i j : ℕ) (hk : 1 ≤ k) (hij : i ≤ j) :
    (n-i).choose k * (n-(j+1)).choose k ≤
      (n-(i+1)).choose k * (n-j).choose k := by
  by_cases hj : k ≤ n-(j+1)
  · let a := n-(j+1)
    let b := n-(i+1)
    have ha : a+1 = n-j := by dsimp [a]; omega
    have hb : b+1 = n-i := by dsimp [b]; omega
    have hab : a ≤ b := by dsimp [a,b]; omega
    have hcmp : (a+1-k)*(b+1) ≤ (b+1-k)*(a+1) := by
      have ka : a+1-k+k=a+1 := by omega
      have kb : b+1-k+k=b+1 := by omega
      nlinarith only [congrArg (· * (b+1)) ka, congrArg (· * (a+1)) kb,
        Nat.mul_le_mul_left k hab]
    rw [← ha, ← hb]
    apply Nat.le_of_mul_le_mul_right (c := (a+1)*(b+1)) _ (by positivity)
    calc
      _ = (b+1).choose k * (a.choose k * (a+1)) * (b+1) := by ring
      _ = ((b+1).choose k * (a+1).choose k) * ((a+1-k)*(b+1)) := by
        rw [Nat.choose_mul_succ_eq]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcmp
      _ = (b.choose k * (b+1)) * (a+1).choose k * (a+1) := by
        rw [Nat.choose_mul_succ_eq]; ring
      _ = _ := by ring
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj), Nat.mul_zero]
    exact Nat.zero_le _

private theorem even_balanced (n k : ℕ) (hk : 1 ≤ k) :
    Cassini.Balanced (fun m => ((n-m).choose k : ℚ)) := by
  have shift (i j d : ℕ) (hi : i+d ≤ j) :
      (n-i).choose k * (n-(j+d)).choose k ≤
        (n-(i+d)).choose k * (n-j).choose k := by
    induction d generalizing i with
    | zero => simp
    | succ d ih =>
      calc
        _ ≤ (n-(i+1)).choose k * (n-(j+d)).choose k :=
          even_choose_step n k i (j+d) hk (by omega)
        _ ≤ _ := by simpa only [show i+1+d=i+(d+1) by omega] using ih (i+1) (by omega)
  intro i j u v hiu huv hvj hsum
  have h := shift i v (u-i) (by omega)
  rw [show v+(u-i)=j by omega, show i+(u-i)=u by omega] at h
  dsimp only
  exact_mod_cast h

private theorem even_weighted_eval (n r k : ℕ) (hr : r ≤ n) :
    (Cassini.weighted r (fun m => ((n-m).choose k : ℚ))).eval 1 = M n r k := by
  simp only [Cassini.weighted, Polynomial.eval_finset_sum, Polynomial.eval_monomial,
    one_pow, mul_one, M, Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro m _ hm
  simp [T, show ¬ m ≤ r from (by simp only [Finset.mem_range] at hm; omega)]

/-- On an even row the Cassini correction is the square of the
largest binomial weight. The total tiling weight is the Fibonacci number. -/
private theorem even_horizontal (n k h : ℕ) (hk : 1 ≤ k) (hr : k+2 = 2*h)
    (hn : k+3 ≤ n) :
    Nat.fib (k+3)^2 * (M n (k+1) k * M n (k+3) k) + M n (k+2) k ^ 2 ≤
      Nat.fib (k+3)^2 * M n (k+2) k ^ 2 := by
  have hc := Cassini.weighted_cassini (r := k+2) (by omega) (even_balanced n k hk)
  rw [show k+2-1=k+1 by omega, even_weighted_eval n (k+2) k (by omega),
    even_weighted_eval n (k+1) k (by omega), even_weighted_eval n (k+3) k hn,
    show (k+2)/2=h by omega, show (k+2+1)/2=h by omega,
    show (-1:ℚ)^(k+2) = 1 by rw [hr, pow_mul, neg_one_sq, one_pow],
    one_mul, ← pow_two] at hc
  have hc' : M n (k+1) k * M n (k+3) k + (n-h).choose k ^ 2 ≤ M n (k+2) k ^ 2 := by
    exact_mod_cast (le_sub_iff_add_le'.mp hc)
  have hrow : ∑ m ∈ range (n+1), T (k+2) m = Nat.fib (k+3) := by
    rw [← sum_tilingRow (k+2)]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro m _ hm
    simp [T, show ¬ m ≤ k+2 from (by simp only [Finset.mem_range] at hm; omega)]
  have hu : M n (k+2) k ≤ Nat.fib (k+3) * (n-h).choose k := by
    rw [M, ← hrow, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro m _
    by_cases hz : T (k+2) m = 0
    · simp [hz]
    have hm := (T_pos_iff (k+2) m).mp (Nat.pos_of_ne_zero hz)
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose k (by omega))
  nlinarith only [Nat.mul_le_mul_left (Nat.fib (k+3)^2) hc', Nat.pow_le_pow_left hu 2]

private theorem even_combine {l x u a b v w k F : ℕ}
    (hu : 0 < u) (hF : 1 < F^2) (ha : l*u ≤ a*v) (hb : u*x ≤ b*w)
    (hc : F^2 * (a*b) + u^2 ≤ F^2*u^2) (hv : v*w*(k+1) < u^2*k) :
    F^2*(k+1)*(l*x) + k*u^2 < F^2*k*u^2 := by
  have hr : F^2*(k+1)*(l*x) + v*w*(k+1) ≤ F^2*(v*w*(k+1)) := by
    apply Nat.le_of_mul_le_mul_right (c := u^2) _ (Nat.pow_pos hu)
    nlinarith only [Nat.mul_le_mul_right (F^2*(k+1)) (Nat.mul_le_mul ha hb),
      Nat.mul_le_mul_right (v*w*(k+1)) hc]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hF.le
  have hzpos : 0 < z := by omega
  rw [hz] at hr ⊢
  nlinarith only [hr, Nat.mul_lt_mul_of_pos_left hv hzpos]

/-- Every supported positive even column strictly beats its own limit.
This is the integer form, with both positive denominators cleared. -/
theorem wordCount_even_fibonacci_bound (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hi : k ≤ (2*n-2)/3) (he : k%2 = 0) :
    Nat.fib (k+3)^2*(k+1)*(wordCount n (k-1)*wordCount n (k+1)) +
      k*wordCount n k^2 < Nat.fib (k+3)^2*k*wordCount n k^2 := by
  rw [wordCount_eq_M n (k-1) hn, wordCount_eq_M n (k+1) hn, wordCount_eq_M n k hn,
    show k-1+2=k+1 by omega]
  have hu : 0 < M n (k+2) k := (diagonal_pos_iff n k).2 (by omega)
  have hF : 1 < Nat.fib (k+3)^2 := by
    have hf : 2 ≤ Nat.fib (k+3) := Nat.fib_mono (show 3 ≤ k+3 by omega)
    exact lt_of_lt_of_le (by decide : 1 < 2^2) (Nat.pow_le_pow_left hf 2)
  by_cases hint : 3*(k+1)+2 ≤ 2*n
  · have ha : M n (k+1) (k-1)*M n (k+2) k ≤ M n (k+1) k*M n (k+2) (k-1) := by
      simpa only [show k-1+1=k by omega] using M_minor n (k+1) (k-1)
    have hb : M n (k+2) k*M n (k+3) (k+1) ≤ M n (k+3) k*M n (k+2) (k+1) := by
      simpa only [Nat.mul_comm] using M_minor n (k+2) k
    have hc := even_horizontal n k ((k+2)/2) hk (by omega) (by omega)
    apply even_combine hu hF ha hb hc
    have hv := M_newton n (k+2) k (by omega) hk (by omega)
    by_contra! hneg
    have hmul := Nat.mul_le_mul_right (n-(k+2+1)/2-k+1) hneg
    nlinarith only [hmul, hv, Nat.mul_pos (Nat.pow_pos (n := 2) hu) hk]
  · have hz : M n (k+1+2) (k+1) = 0 := by
      have := diagonal_pos_iff n (k+1)
      omega
    rw [hz, Nat.mul_zero, Nat.mul_zero, Nat.zero_add]
    nlinarith only [Nat.mul_lt_mul_of_pos_right hF (Nat.mul_pos hk (Nat.pow_pos (n := 2) hu))]

/-- The scaled gap on every positive even column exceeds its Fibonacci
limit, including at the last positive coefficient. -/
theorem scaledGap_even_fibonacci_bound (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hi : k ≤ (2*n-2)/3) (he : k%2 = 0) :
    1 + (k : ℝ)/(Nat.fib (k+3) : ℝ)^2 < scaledGap n k := by
  have hu : 0 < wordCount n k := by
    rw [wordCount_eq_M n k hn]
    exact (diagonal_pos_iff n k).2 (by omega)
  have hU : 0 < (wordCount n k : ℝ) := by exact_mod_cast hu
  have hF : 0 < (Nat.fib (k+3) : ℝ) := by
    exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < k+3))
  have hb : (Nat.fib (k+3) : ℝ)^2*((k : ℝ)+1)*
      ((wordCount n (k-1) : ℝ)*(wordCount n (k+1) : ℝ)) +
      (k : ℝ)*(wordCount n k : ℝ)^2 <
      (Nat.fib (k+3) : ℝ)^2*(k : ℝ)*(wordCount n k : ℝ)^2 := by
    exact_mod_cast wordCount_even_fibonacci_bound n k hn hk hi he
  unfold scaledGap
  field_simp [ne_of_gt hU, ne_of_gt hF]
  nlinarith only [hb]

end Patterns
