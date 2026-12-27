import Patterns.AxisPressureRows

/-!
# Nonnegative renewal in word length

Each monomer shifts the length by one of p possible amounts.
A dimer uses the free row and contributes two score increments.
This keeps every coefficient of the recurrence nonnegative.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure

open Finset

variable {Z : ℝ} (m : Model Z) {p n k : ℕ} {x t : ℝ}

def earlier (p n : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => freeRow m p n k

theorem shifted_sum (h : p ≤ n) (k : ℕ) :
    (∑ i ∈ range p, row (bare m) p k n k (0+i+1)) =
      ∑ i ∈ range p, mainRow m p (n-(i+1)) k := by
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [zero_add,row_shift,if_pos (by omega)]
  rfl

theorem one_more (h : p ≤ n) (k : ℕ) :
    plain m p (k+1) n k = (∑ i ∈ range p, mainRow m p (n-(i+1)) k) +
      m.z * earlier m p (n-p) k := by
  rw [← shifted_sum m h]
  unfold plain
  cases k with
  | zero =>
    rw [row,show (bare m).boundary=0 by rfl,zero_mul,earlier,mul_zero] <;> rfl
  | succ k =>
    rw [row,earlier,zero_add,row_shift (bare m) p (k+1) n k p,if_pos h] <;> rfl

theorem renewal (h : p ≤ n) (k : ℕ) :
    mainRow m p (n+1) (k+1) = mainRow m p n (k+1) +
      ((∑ i ∈ range p, mainRow m p (n-(i+1)) k) + m.z * earlier m p (n-p) k) := by
  rw [mainRow,mainRow,plain_pascal,one_more m h]

end Patterns.Weighted.AxisPressure
