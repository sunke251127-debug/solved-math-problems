import Patterns.WeightedRows

/-!
# Two rows for the unmarked orientation

The main row is the original score distribution in direction III.
The second row has one extra free slot. Both vanish beyond the
length, so their tilted sums need no infinite series.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure

open Finset

variable {Z : ℝ} (m : Model Z) {p n k : ℕ} {x t : ℝ}

def mainRow (p n k : ℕ) := plain m p k n k
def freeRow (p n k : ℕ) := plain m p k n (k+1)

theorem zero_score (p n : ℕ) : mainRow m p n 0 = 1 := by
  simp [mainRow,plain,row,shifted]

theorem free_zero (p n : ℕ) : freeRow m p n 0 = (n:ℝ) := by
  simp [freeRow,plain,row,shifted]

theorem coeff_nn (p s n r a : ℕ) : 0 ≤ row m p s n r a := by
  have hh (b : ℕ) : 0 ≤ shifted n s b := by
    unfold shifted
    split <;> positivity
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => exact hh a
    | 1 =>
      rw [row]
      exact add_nonneg (sum_nonneg fun _ _ => hh _) (mul_nonneg m.hb (hh _))
    | j+2 =>
      rw [row]
      exact add_nonneg (sum_nonneg fun _ _ => ih (j+1) (by omega) _)
        (mul_nonneg m.hz (ih j (by omega) _))

theorem main_nn (p n k : ℕ) : 0 ≤ mainRow m p n k :=
  coeff_nn (bare m) p k n k 0

theorem free_nn (p n k : ℕ) : 0 ≤ freeRow m p n k :=
  coeff_nn (bare m) p (k+1) n k 0

theorem beyond {s : ℕ} (hs : n < s) (p r a : ℕ) : row m p s n r a = 0 := by
  have he (b : ℕ) : shifted n s b = 0 := by
    unfold shifted
    split
    · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
    rfl
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => exact he a
    | 1 => simp [row,he]
    | j+2 => simp [row,ih j (by omega),ih (j+1) (by omega)]

theorem main_out (p : ℕ) (h : n < k) : mainRow m p n k = 0 :=
  beyond (bare m) h p k 0

theorem free_out (p : ℕ) (h : n ≤ k) : freeRow m p n k = 0 :=
  beyond (bare m) (Nat.lt_succ_of_le h) p k 0

theorem free_succ (p n k : ℕ) :
    freeRow m p (n+1) k = freeRow m p n k + mainRow m p n k :=
  plain_pascal m p k n k

end Patterns.Weighted.AxisPressure
