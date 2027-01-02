import Patterns.DimerSignEvaluate
import Patterns.DimerSignSupport
import Patterns.ExcessRows

/-!
# The finite row with its original length guard

The slack index in D is an integer. This restores the same
guard as in the literal shifted binomial, even when the bottom
index is zero. The evaluation cutoff can differ from the tiling
length by one in either direction.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {r i t : ℕ}

theorem original_shift (n s a : ℕ) :
    shifted n s a = D s ((n:ℤ)-a-s) := by
  rw [shifted,D,show (s:ℤ)+(n-a-s)=n-a by omega]
  split
  next h =>
    rw [show (n:ℤ)-a=((n-a:ℕ):ℤ) by omega,bin_nat]
  next h =>
    rw [bin_out (by omega : (s:ℤ) < 0 ∨ (n:ℤ)-a < s)]

theorem original_term (z : ℝ) (s n a : ℕ) (hi : i ≤ r) :
    Excess.term z s n r a i = coef ((n:ℤ)-a) s r i * z^i := by
  rw [Excess.term,coef,W,original_shift,
    show (r:ℤ)-i=((r-i:ℕ):ℤ) by omega,bin_nat,
    show (n:ℤ)-(a+(r-i):ℕ)-s=n-a-s-r+i by omega]
  ring

theorem plain_eval (z : ℝ) (s n r a : ℕ) :
    Excess.plain z s n r a = evaluate r (coef ((n:ℤ)-a) s r) z := by
  unfold Excess.plain evaluate
  apply sum_congr rfl
  intro i hi
  exact original_term z _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))

theorem cutoff_eq (z : ℝ) (f : ℤ → ℝ) {l u : ℕ} (h : l ≤ u)
    (hh : ∀ i : ℕ, l < i → f i = 0) :
    evaluate l f z = evaluate u f z := by
  unfold evaluate
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  rw [mem_range] at hi
  rw [hh i (by omega),zero_mul]

theorem original_plain (z : ℝ) (s n a : ℕ) (ht : r ≤ t+1) :
    Excess.plain z s n r a = evaluate t (coef ((n:ℤ)-a) s r) z := by
  rw [plain_eval]
  rcases le_total r t with h|h
  · apply cutoff_eq z _ h
    intro i hi
    exact coef_out _ _ (by omega)
  symm
  apply cutoff_eq z _ h
  intro i hi
  exact coef_out _ _ (by omega)

end Patterns.Weighted.DimerSign
