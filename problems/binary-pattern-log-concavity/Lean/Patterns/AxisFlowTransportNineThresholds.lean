import Patterns.AxisFlowTransportNineFrom40

/-!
# Combining the four length thresholds

For one or two extra hits take the bounds from twelve and
twenty-one. The bound from thirty covers three and four extra
hits. From forty the number of hits is unrestricted.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem nine_thresholds (hx : 5 ≤ X) (hd : 1 ≤ d) (ht : 40 ≤ t ∨ 9*d+3 ≤ t) :
    ∃ z : ℝ, 18*(7*(d:ℝ)-1)^2 ≤ z*(d:ℝ)^2 ∧
      z*(X+1)*(X+3)*((t:ℝ)+2)*(t+3) ≤ 4*((t:ℝ)+1)*ninePoly X t := by
  by_cases hh : 40 ≤ t
  · refine ⟨882,?_,nine_from_40 hx (by exact_mod_cast hh)⟩
    linarith only [show (1:ℝ) ≤ d by exact_mod_cast hd]
  rcases (show d=1 ∨ d=2 ∨ d=3 ∨ d=4 by omega) with h|h|h|h
  · refine ⟨648,?_,nine_from_12 hx (by exact_mod_cast (by omega : 12 ≤ t))⟩
    norm_num [h]
  · refine ⟨761,?_,nine_from_21 hx (by exact_mod_cast (by omega : 21 ≤ t))⟩
    norm_num [h]
  · refine ⟨822,?_,nine_from_30 hx (by exact_mod_cast (by omega : 30 ≤ t))⟩
    norm_num [h]
  refine ⟨822,?_,nine_from_30 hx (by exact_mod_cast (by omega : 30 ≤ t))⟩
  norm_num [h]

theorem nine_length_bound (hx : 5 ≤ X) (hd : 1 ≤ d) (ht : 40 ≤ t ∨ 9*d+3 ≤ t) :
    18*(7*(d:ℝ)-1)^2*(X+1)*(X+3)*((t:ℝ)+2)*(t+3) ≤
      (d:ℝ)^2*(4*((t:ℝ)+1)*ninePoly X t) := by
  obtain ⟨z,hz,he⟩ := nine_thresholds hx hd ht
  have hx' : 0 < X := by linarith
  linarith only [mul_le_mul_of_nonneg_right hz
    (show 0 ≤ (X+1)*(X+3)*((t:ℝ)+2)*(t+3) by positivity),
    mul_le_mul_of_nonneg_left he (sq_nonneg (d:ℝ))]

end Patterns.Weighted.AxisFlow
