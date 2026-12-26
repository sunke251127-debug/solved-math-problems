import Patterns.LongPatternError

/-!
# A common radius at scores k−1, k and k+1

There are at most k+2 recursion steps, one fewer than the budget
parameter k+3. Keeping that one step in reserve gives an order
1/n lower bound even at the endpoint of the pattern range.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern

def radius (k : ℕ) : ℝ := ((k:ℝ)+2)/(4*((k:ℝ)+3))
def retained (k : ℕ) : ℝ := 1/((k:ℝ)+3)

theorem radius_nonnegative (k : ℕ) : 0 ≤ radius k := by unfold radius; positivity

theorem retained_pos (k : ℕ) : 0 < retained k := by unfold retained; positivity

theorem radius_eq (k : ℕ) : retained k = 1-4*radius k := by
  unfold retained radius
  field_simp
  ring

theorem cost_le {z : ℝ} {p r k : ℕ} (hp : 1 ≤ p) (hz : 0 ≤ z)
    (h : 32*((k:ℝ)+3)^2*z ≤ p) (hr : r ≤ k+2) :
    (r:ℝ)*price (k+3) p z ≤ radius k := by
  have hh := price_le (M:=k+3) hp hz (by push_cast; exact h) (k+3) le_rfl
  push_cast at hh
  have h' : (r:ℝ) ≤ (k:ℝ)+2 := by exact_mod_cast hr
  refine (mul_le_mul_of_nonneg_right h' (price_nonnegative (k+3) p hz)).trans ?_
  rw [radius,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (k:ℝ)+2 by positivity)]

end Patterns.Weighted.LongPattern
