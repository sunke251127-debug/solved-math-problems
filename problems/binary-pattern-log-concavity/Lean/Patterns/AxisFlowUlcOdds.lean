import Patterns.AxisFlowUlcFixed

/-!
# Boundary odds at arbitrary lengths

For the ratio of the two first-boundary counts, the two useful
lower bounds come from dropping the cap and keeping it, respectively.
The matching upper bound uses their sum. This avoids splitting the
length range at the number of free coordinates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def hitOdds (p s q t : ℕ) : ℝ := boxes p s q (t+1) / boxes p s (q+1) t

theorem odds_nonneg (p s q t : ℕ) : 0 ≤ hitOdds p s q t :=
  div_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _)

theorem odds_times (hp : 1 ≤ p) (s q t : ℕ) :
    hitOdds p s q t * boxes p s (q+1) t = boxes p s q (t+1) :=
  div_mul_cancel₀ _ (boxes_pos hp _ _ _).ne'

theorem odds_floor (hp : 1 ≤ p) (s q t : ℕ) :
    ((s:ℝ)+1)/(t+1:ℝ) ≤ hitOdds p s q t ∧ 1/(p:ℝ) ≤ hitOdds p s q t := by
  unfold hitOdds
  constructor
  · rw [div_le_div_iff₀ (by positivity) (boxes_pos hp _ _ _)]
    linarith only [(trade p s q t).1,mul_le_mul_of_nonneg_left (boxes_gate_le p s q t)
      (show 0 ≤ (s:ℝ)+1 by positivity)]
  have h : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  rw [div_le_div_iff₀ h (boxes_pos hp _ _ _)]
  linarith only [boxes_times p s q t,
    mul_le_mul_of_nonneg_left (boxes_increasing p s q (Nat.le_succ t)) h.le]

theorem odds_ceiling (hp : 1 ≤ p) (s q t : ℕ) :
    hitOdds p s q t ≤ ((s:ℝ)+q+1)/(s+1:ℝ)*(((s:ℝ)+1)/(t+1:ℝ)+1/(p:ℝ)) := by
  have h : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hz := boxes_pos hp s (q+1) t
  unfold hitOdds
  field_simp
  linarith only [
    mul_le_mul_of_nonneg_left (trade p s q t).2 (show 0 ≤ ((s:ℝ)+1)*p by positivity),
    mul_le_mul_of_nonneg_left (gate_fraction p s q t) (show 0 ≤ (s:ℝ)+q+1 by positivity),
    mul_nonneg (show 0 ≤ (s:ℝ)+q+1 by positivity) hz.le]

end Patterns.Weighted.AxisFlow
