import Patterns.LongPatternMean
import Patterns.WeightedRows

/-!
# Monotone rows at arbitrary nonnegative activity

An interval of t shifts costs at most t. Keeping just these summands
gives a lower bound without dividing by the row, including at its zeros.
-/

noncomputable section
namespace Patterns.Weighted.Uniform
open Finset

variable {Z : ℝ} (m : Model Z) {p s n r a t : ℕ}

def block (p : ℕ) (f : ℕ → ℝ) (a : ℕ) := ∑ i ∈ range p, f (a+i+1)

theorem block_le {f : ℕ → ℝ} (hf : Antitone f) (p a : ℕ) :
    block p f a ≤ p * f a := by
  calc
    _ ≤ ∑ _i ∈ range p, f a := sum_le_sum fun i _ => hf (by omega)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem nonnegative (p s n r a : ℕ) : 0 ≤ row m p s n r a := by
  induction r using Nat.twoStepInduction generalizing a with
  | zero =>
    rw [row]
    exact LongPattern.shift_nonnegative _ _ _
  | one =>
    rw [row]
    exact add_nonneg (sum_nonneg fun _ _ => LongPattern.shift_nonnegative _ _ _)
      (mul_nonneg m.hb (LongPattern.shift_nonnegative _ _ _))
  | more r ih ih' =>
    rw [row]
    exact add_nonneg (sum_nonneg fun _ _ => ih' _) (mul_nonneg m.hz (ih _))

theorem anti (p s n r : ℕ) : Antitone (row m p s n r) := by
  induction r using Nat.twoStepInduction with
  | zero =>
    intro a b h
    simpa only [row] using LongPattern.shift_anti n s h
  | one =>
    intro a b h
    rw [row,row]
    exact add_le_add (sum_le_sum fun i _ => LongPattern.shift_anti n s (by omega))
      (mul_le_mul_of_nonneg_left (LongPattern.shift_anti n s h) m.hb)
  | more r ih ih' =>
    intro a b h
    rw [row,row]
    exact add_le_add (sum_le_sum fun i _ => ih' (by omega))
      (mul_le_mul_of_nonneg_left (ih (by omega)) m.hz)

theorem outside (h : n < a) (p s r : ℕ) : row m p s n r a = 0 := by
  rw [row_shift,if_neg (Nat.not_le.mpr h)]

theorem step_le (p s n r a : ℕ) :
    block p (row m p s n r) a ≤ row m p s n (r+1) a := by
  cases r with
  | zero =>
    simp only [block,row]
    exact le_add_of_nonneg_right (mul_nonneg m.hb (LongPattern.shift_nonnegative _ _ _))
  | succ r =>
    rw [row m p s n (r+1+1)]
    exact le_add_of_nonneg_right (mul_nonneg m.hz (nonnegative m _ _ _ _ _))

theorem step_lower (ht : t ≤ p) (s n r a : ℕ) :
    (t:ℝ) * row m p s n r (a+t) ≤ row m p s n (r+1) a := by
  refine le_trans ?_ (step_le m p s n r a)
  calc
    _ = ∑ _i ∈ range t, row m p s n r (a+t) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ ∑ i ∈ range t, row m p s n r (a+i+1) := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact anti m p s n r (by omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono ht)
      (fun _ _ _ => nonnegative m _ _ _ _ _)

end Patterns.Weighted.Uniform
