import Patterns.WeightedRows

/-!
# Separating the weight from the orientation data

The coefficient at shift a uses a free binomial degree s.
Every ordinary tile shifts by an integer between 1 and p.
The double tile shifts by p, costs two score units and
carries the activity z.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {z : ℝ}

def main (p n s : ℕ) : ℕ → ℕ → ℝ → ℝ
  | 0, a, _ => shifted n s a
  | 1, a, _ => ∑ i ∈ range p, shifted n s (a+i+1)
  | j+2, a, z => (∑ i ∈ range p, main p n s (j+1) (a+i+1) z) +
      z * main p n s j (a+p) z

def marked (p n s : ℕ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | 1, _, _ => 0
  | j+2, a, z => (∑ i ∈ range p, marked p n s (j+1) (a+i+1) z) +
      (main p n s j (a+p) z + z * marked p n s j (a+p) z)

def singles (p n s r a : ℕ) (z : ℝ) :=
  (r:ℝ)*main p n s r a z - 2*z*marked p n s r a z

theorem kernel_eq {Z : ℝ} (m : Model Z) (p n s r a : ℕ) :
    main p n s r a m.z = row (bare m) p s n r a := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => rfl
    | 1 => simp [main,row,bare]
    | j+2 =>
      rw [main,row]
      simp only [ih (j+1) (by omega),ih j (by omega)]
      rfl

theorem main_nn (p n s r a : ℕ) (hz : 0 ≤ z) : 0 ≤ main p n s r a z := by
  have hh (i : ℕ) : 0 ≤ shifted n s i := by
    unfold shifted
    split <;> positivity
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => exact hh _
    | 1 =>
      rw [main]
      exact sum_nonneg fun _ _ => hh _
    | j+2 =>
      rw [main]
      exact add_nonneg (sum_nonneg fun _ _ => ih (j+1) (by omega) _)
        (mul_nonneg hz (ih j (by omega) _))

theorem marked_nn (p n s r a : ℕ) (hz : 0 ≤ z) : 0 ≤ marked p n s r a z := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 | 1 => exact le_rfl
    | j+2 =>
      rw [marked]
      exact add_nonneg (sum_nonneg fun _ _ => ih (j+1) (by omega) _)
        (add_nonneg (main_nn _ _ _ _ _ hz) (mul_nonneg hz (ih j (by omega) _)))

end Patterns.Weighted.AxisFlow
