import Patterns.AxisFlowTransportShiftFloor

/-!
# A uniform reverse budget

Use the extra q in the estimate for the binomial multiplier.
This gives a budget for every nonnegative additive allowance,
starting at score four.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem shift_cost_mul (k q : ℕ) :
    ((q:ℝ)+1)*(q+2)*((k:ℝ)+1)^2*shiftPairCost k q =
      4*((k:ℝ)+1)^2+5*((q:ℝ)+2)*(k+1) := by
  unfold shiftPairCost
  field_simp <;> ring

theorem shift_budget (hp : 5 ≤ p) (hk : 4 ≤ k) (hs : k ≤ s) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : 15 ≤ A*(p:ℝ)^2) (hm : k+1+q ≤ 2*(m+1)) (t : ℕ) :
    ScoreBudget p k s q m t A B (shiftPairCost k q) := by
  have hh : 12 ≤ A*prevRate p s q t := by
    linarith only [he,mul_le_mul_of_nonneg_left (shift_previous hp (hk.trans hs) q t) ha]
  have hl : (k:ℝ)+1+q ≤ 2*((m:ℝ)+1) := by exact_mod_cast hm
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have h : 4*((k:ℝ)+1)+5*((q:ℝ)+2) ≤ 12*((m:ℝ)+1) := by
    linarith only [hl,hk',Nat.cast_nonneg (α:=ℝ) q]
  rw [ScoreBudget,shift_cost_mul]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (k:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ ((k:ℝ)+1)*(m+1) by positivity),
    show 0 ≤ B*((q:ℝ)+1)*(q+2) by positivity]

theorem EdgeRate.shift (he : EdgeRate p A) (hp : 5 ≤ p) (ha : 0 ≤ A) :
    15 ≤ A*(p:ℝ)^2 := by
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  rcases he with hl|hl
  · linarith only [mul_le_mul hl (pow_le_pow_left₀ (by norm_num) hp' 2) (by norm_num) ha]
  linarith only [hl,mul_le_mul_of_nonneg_left hp' ha,ha]

end Patterns.Weighted.AxisFlow
