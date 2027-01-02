import Patterns.LongPatternRatio

/-!
# A length-independent budget for replacing two single steps

At most 8 M z / p is charged per step. A row has at most M steps.
The radius 1/4 leaves a strict margin in the finite cross inequality.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern

def price (M p : ℕ) (z : ℝ) := 8*(M:ℝ)*z/p

variable {p M : ℕ} {z q : ℝ}

theorem price_nonnegative (M p : ℕ) (hz : 0 ≤ z) :
    0 ≤ price M p z := by unfold price; positivity

theorem price_le (hp : 1 ≤ p) (hz : 0 ≤ z)
    (h : 32*(M:ℝ)^2*z ≤ p) (r : ℕ) (hr : r ≤ M) :
    (r:ℝ)*price M p z ≤ 1/4 := by
  have hpr : (0:ℝ) < p := by exact_mod_cast hp
  refine (mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ M by exact_mod_cast hr)
    (price_nonnegative M p hz)).trans ?_
  rw [price,← mul_div_assoc,div_le_iff₀ hpr]
  linarith only [h]

theorem price_step (hp : 1 ≤ p) (hM : 1 ≤ M) (hz : 0 ≤ z)
    (h : 32*(M:ℝ)^2*z ≤ p) (r : ℕ) (hr : r ≤ M)
    (hq : 0 ≤ q) (hqz : q*(p:ℝ)^2 ≤ z) :
    (1-q)*(((r:ℝ)+1)*price M p z) + q*(3*((r:ℝ)*price M p z) + 3*(2*(M:ℝ)*p))
      ≤ ((r:ℝ)+2)*price M p z := by
  have hpr : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hMr : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hd := price_le hp hz h r hr
  have hpM : (1:ℝ) ≤ (M:ℝ)*p := one_le_mul_of_one_le_of_one_le hMr hpr
  have hA : 3*((r:ℝ)*price M p z) + 3*(2*(M:ℝ)*p) ≤ 8*(M:ℝ)*p := by
    linarith only [hd,hpM]
  have hB : q*(8*(M:ℝ)*p) ≤ price M p z := by
    rw [price,le_div_iff₀ (zero_lt_one.trans_le hpr)]
    linarith only [mul_le_mul_of_nonneg_left hqz (show (0:ℝ) ≤ 8*(M:ℝ) by positivity)]
  have hd' : 0 ≤ ((r:ℝ)+1)*price M p z :=
    mul_nonneg (by positivity) (price_nonnegative M p hz)
  linarith only [(mul_le_mul_of_nonneg_left hA hq).trans hB,mul_nonneg hq hd']

end Patterns.Weighted.LongPattern
