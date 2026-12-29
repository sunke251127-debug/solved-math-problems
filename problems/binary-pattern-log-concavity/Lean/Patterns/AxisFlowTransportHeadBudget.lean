import Patterns.AxisFlowTransportMomentSmall

/-!
# A criterion for using the whole mixed product

Scale the single-hit comparison by the square of the hit
difference. This supplies the second branch of the direct cost
test without dividing by a length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem head_scale (hp : 2 ≤ p) (hd : 1 ≤ d) (t : ℕ) :
    ((t:ℝ)+((p:ℝ)-2)*d)*((t:ℝ)+((p:ℝ)-2)*d+1) ≤
      (d:ℝ)^2*(((t:ℝ)+((p:ℝ)-2))*((t:ℝ)+((p:ℝ)-2)+1)) := by
  have hp' : 0 ≤ (p:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast hp)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl : (t:ℝ)+((p:ℝ)-2)*d ≤ (d:ℝ)*(t+((p:ℝ)-2)) := by
    linarith only [mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α:=ℝ) t)]
  have hr : (t:ℝ)+((p:ℝ)-2)*d+1 ≤ (d:ℝ)*(t+((p:ℝ)-2)+1) := by linarith only [hl,hd']
  exact (mul_le_mul hl hr (by positivity) (by positivity)).trans (le_of_eq (by ring))

theorem head_budget (hp : 1 ≤ p) (hi : 1 ≤ i) (ha : 0 ≤ A) (k s q t : ℕ) :
    ScoreBudget p k s q (q+i) t A 0
      (A*prevRate p s q t/(((k:ℝ)+1)*(q+1))) := by
  have hm : (q:ℝ)+2 ≤ ((q+i:ℕ):ℝ)+1 := by exact_mod_cast (by omega : q+2 ≤ q+i+1)
  have hh := mul_le_mul_of_nonneg_right hm (mul_nonneg (show 0 ≤ A*((k:ℝ)+1) by positivity)
    (prev_rate_pos hp s q t).le)
  rw [ScoreBudget,zero_mul,zero_mul,add_zero,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ ((k:ℝ)+1)*(q+1) by positivity)]

end Patterns.Weighted.AxisFlow
