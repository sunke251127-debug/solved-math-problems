import Patterns.LongSupport

/-! Low tiling indices and polynomial expressions for the shifted kernel.
The shifts are truncated before casting to the reals. -/

noncomputable section
namespace Patterns.Weighted.First
open LongRow Finset

private theorem trim (z : ℝ) (N p g s r : ℕ) (hr : r ≤ 3) :
    table z N p (g+3) 0 s r = table z N p 3 0 s r := by
  induction g with
  | zero => rfl
  | succ g ih =>
    have hd : layer z N (0+p*(g+4)) s r (g+4) = 0 := by
      apply sum_eq_zero
      intro i _
      simp [term, Nat.choose_eq_zero_of_lt (show r-i < g+4 by omega)]
    unfold table at ih ⊢
    rw [sum_range_succ, hd, add_zero, ih]

theorem low_words (w : Family) (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ 2) :
    w.words n k =
      let A := table w.z (n-w.offset) (w.a+w.b) 3 0 (k+w.model.degreeShift)
      A (k+w.model.rowShift) +
        (if k+w.model.rowShift = 0 then 0 else w.model.boundary*A (k+w.model.rowShift-1)) := by
  have hg : n < (w.a+w.b)*(n+3+1) :=
    lt_of_lt_of_le (by omega : n < n+3+1) (Nat.le_mul_of_pos_left _ w.hp)
  have hr : w.model.rowShift ≤ 1 := by unfold Family.model; simp; split <;> omega
  rw [words_table w n k (n+3) hn hg]
  dsimp only
  rw [trim _ _ _ n _ _ (by omega), trim _ _ _ n _ _ (by omega)]

def b2 (x : ℝ) := x*(x-1)/2
def b3 (x : ℝ) := x*(x-1)*(x-2)/6
def b4 (x : ℝ) := x*(x-1)*(x-2)*(x-3)/24
def b5 (x : ℝ) := x*(x-1)*(x-2)*(x-3)*(x-4)/120

private theorem falling (a s : ℕ) :
    (a.descFactorial (s+1):ℝ) = ((a:ℝ)-s)*(a.descFactorial s:ℝ) := by
  by_cases h : s ≤ a
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h]
  · rw [Nat.descFactorial_succ, Nat.sub_eq_zero_of_le (by omega), zero_mul,
      Nat.descFactorial_eq_factorial_mul_choose,
      Nat.choose_eq_zero_of_lt (by omega)]
    simp

private theorem shift (n a s : ℕ) (hs : 1 ≤ s) :
    shifted n s a = ((n-a).descFactorial s:ℝ)/(s.factorial:ℝ) := by
  have h0 : 0 < (s.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos s
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_cancel_left₀ _ h0.ne']
  unfold shifted
  split
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (show n-a < s by omega), Nat.cast_zero]

theorem s1 (n a : ℕ) : shifted n 1 a = ((n-a:ℕ):ℝ) := by
  simp [shift _ _ _ (show 1 ≤ 1 by decide)]

theorem s2 (n a : ℕ) : shifted n 2 a = b2 ((n-a:ℕ):ℝ) := by
  rw [shift _ _ _ (by decide), falling, falling]
  norm_num [Nat.factorial,b2]
  ring

theorem s3 (n a : ℕ) : shifted n 3 a = b3 ((n-a:ℕ):ℝ) := by
  rw [shift _ _ _ (by decide), falling, falling, falling]
  norm_num [Nat.factorial,b3]
  ring

theorem s4 (n a : ℕ) : shifted n 4 a = b4 ((n-a:ℕ):ℝ) := by
  rw [shift _ _ _ (by decide), falling, falling, falling, falling]
  norm_num [Nat.factorial,b4]
  ring

theorem s5 (n a : ℕ) : shifted n 5 a = b5 ((n-a:ℕ):ℝ) := by
  rw [shift _ _ _ (by decide), falling, falling, falling, falling, falling]
  norm_num [Nat.factorial,b5]
  ring

theorem t0 (z : ℝ) (N p s : ℕ) :
    table z N p 3 0 s 0 = shifted N s 0 := by
  norm_num [table,layer,term,sum_range_succ,Nat.choose]

theorem t1 (z : ℝ) (N p s : ℕ) :
    table z N p 3 0 s 1 = shifted N (s+1) 0 - shifted N (s+1) p := by
  norm_num [table,layer,term,sum_range_succ,Nat.choose]
  ring

theorem t2 (z : ℝ) (N p s : ℕ) :
    table z N p 3 0 s 2 =
      shifted N (s+2) 0 - 2*shifted N (s+2) p + shifted N (s+2) (p*2) +
        z*shifted N s p := by
  norm_num [table,layer,term,sum_range_succ,Nat.choose]
  ring

theorem t3 (z : ℝ) (N p s : ℕ) :
    table z N p 3 0 s 3 =
      shifted N (s+3) 0 - 3*shifted N (s+3) p + 3*shifted N (s+3) (p*2) -
        shifted N (s+3) (p*3) + 2*z*(shifted N (s+1) p - shifted N (s+1) (p*2)) := by
  norm_num [table,layer,term,sum_range_succ,Nat.choose, show s+3-2=s+1 by omega]
  ring

end Patterns.Weighted.First
