import Patterns.RatioMargin

/-!
# Comparing the leading coefficients of three words

An odd top count uses a single ordinary step, or a boundary step.
The coefficient b records any extra nonnegative contribution to the
middle term. Dropping it leaves precisely the binomial product.
-/

noncomputable section
namespace Patterns.Weighted.Ratio
open Finset

variable {p P m k j s : ℕ} {b : ℝ}

def middle (d p s m : ℕ) (b : ℝ) :=
  ((m:ℝ)+1)*(∑ i ∈ range p, ((d+p+s+1-(i+1)).choose s : ℝ)) + b

theorem middle_pos (d m s : ℕ) (hp : 1 ≤ p) (hb : 0 ≤ b) :
    0 < middle d p s m b := by
  rw [middle,sum_eq]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (by positivity) (sub_pos.mpr (strict d hp s))) hb

theorem coefficient (d k m : ℕ) (hp : 1 ≤ p) (hl : 1 ≤ s) :
    ((k:ℝ)+1)*((d+p+s+1).choose (s-1):ℝ)*((d+s+1).choose (s+1):ℝ) /
      (middle d p s m 0)^2 =
      ((k:ℝ)+1)*s/(4*((m:ℝ)+1)^2) * A p (s+1) (d+p+1) := by
  have hn := sub_pos.mpr (strict d hp s)
  rw [row_left d p s hl,middle,sum_eq,add_zero,formula_rows,
    show ((d+s+1).choose (s+1):ℝ) = bin d (s+1) by rw [bin,Nat.add_assoc],
    Nat.cast_add,Nat.cast_one]
  field_simp <;> ring

theorem leading (hP : 1 ≤ P) (hp : P ≤ p) (hj : j ≤ P)
    (hr : j ≤ 2*m+1) (hk : k ≤ 2*m+1) (hs : s ≤ k+1) (hl : 1 ≤ s)
    (d : ℕ) (hb : 0 ≤ b) :
    ((k:ℝ)+1)*((d+p+s+1).choose (s-1):ℝ)*((d+s+1).choose (s+1):ℝ) /
      (middle d p s m b)^2 < 4/(((j:ℝ)+2)*(P:ℝ)^2) := by
  have he := margin hP hp hj hr hk hs hl d
  rw [← coefficient d k m (hP.trans hp) hl] at he
  refine lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity)
    (sq_pos_of_pos (middle_pos d _ _ (hP.trans hp) (le_refl 0))) ?_) he
  exact pow_le_pow_left₀ (middle_pos d _ _ (hP.trans hp) le_rfl).le
    (add_le_add le_rfl hb) _

end Patterns.Weighted.Ratio
