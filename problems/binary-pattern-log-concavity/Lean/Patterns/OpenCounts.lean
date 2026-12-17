import Patterns.FirstLayers

/-! Three small column indices at arbitrary word and pattern lengths.
The falling factorial form keeps integer tests independent of n!. -/

namespace Patterns.Weighted.LongRow
open Finset

def shortBin (n k : ℕ) := n.descFactorial k / k.factorial

private theorem bin_value (n k : ℕ) : shortBin n k = n.choose k := by
  unfold shortBin
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]

def oneCount (n p : ℕ) : ℤ :=
  (shortBin n 3:ℤ)-shortBin (n-p) 3

def twoCount (n p : ℕ) : ℤ :=
  (shortBin n 5:ℤ)-2*shortBin (n-p) 5+shortBin (n-p*2) 5+shortBin (n-p) 3

def threeCount (n p : ℕ) : ℤ :=
  (shortBin n 7:ℤ)-3*shortBin (n-p) 7+3*shortBin (n-p*2) 7-shortBin (n-p*3) 7+
  2*((shortBin (n-p) 5:ℤ)-shortBin (n-p*2) 5)

private theorem short_shift (n k a : ℕ) (hk : 1 ≤ k) :
    shifted n k a = (shortBin (n-a) k:ℝ) := by
  rw [bin_value]
  unfold shifted
  split
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : n-a < k),Nat.cast_zero]

private theorem three_layers (z : ℝ) (N p g s r : ℕ) (hr : r ≤ 3) :
    table z N p (g+3) 0 s r = table z N p 3 0 s r := by
  induction g with
  | zero => rfl
  | succ g ih =>
    have hd : layer z N (0+p*(g+4)) s r (g+4) = 0 := by
      apply sum_eq_zero
      intro i _
      simp [term,Nat.choose_eq_zero_of_lt (show r-i < g+4 by omega)]
    unfold table at ih ⊢
    rw [sum_range_succ,hd,add_zero,ih]

theorem first_three (w : Family) (n : ℕ) (hn : 1 ≤ n)
    (hb : w.base=true) (hs : w.start=true) (hz : w.z=1) :
    w.words n 1 = (oneCount n (w.a+w.b):ℝ) ∧
    w.words n 2 = (twoCount n (w.a+w.b):ℝ) ∧
    w.words n 3 = (threeCount n (w.a+w.b):ℝ) := by
  have hh (k : ℕ) (hk : k ≤ 3) :
      w.words n k = table 1 n (w.a+w.b) 3 0 (k+1) k := by
    have hg : n < (w.a+w.b)*(n+3+1) :=
      lt_of_lt_of_le (by omega : n < n+3+1) (Nat.le_mul_of_pos_left _ w.hp)
    rw [words_table w n k (n+3) hn hg]
    simp [Family.offset,Family.model,hb,hs,hz,three_layers _ _ _ _ _ _ hk]
  rw [hh 1 (by decide),hh 2 (by decide),hh 3 (by decide),First.t1,First.t2,First.t3]
  norm_num [oneCount,twoCount,threeCount,short_shift _ 3 _ (by decide),
    short_shift _ 5 _ (by decide),short_shift _ 7 _ (by decide)]

end Patterns.Weighted.LongRow
