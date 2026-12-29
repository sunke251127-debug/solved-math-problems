import Patterns.AxisFlowTransportWindowShare

/-!
# Monotonicity of the remaining share

Moving to a later length increases the relative size of the
last term. Adding more bounded parts has the opposite effect.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_share_time (hp : 1 ≤ p) (s q : ℕ) :
    Antitone (windowShare p s q) := by
  intro i j hij
  rw [windowShare,windowShare]
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (boxes_pos hp _ _ _) (boxes_pos hp _ _ _)]
  linarith only [mul_le_mul_of_nonneg_left (window_order hp s q i j hij)
    (Nat.cast_nonneg (α:=ℝ) p)]

theorem window_share_gate (hp : 1 ≤ p) (hq : q ≤ u) (s t : ℕ) :
    windowShare p s q t ≤ windowShare p s u t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hq
  have he := peak (window_order hp s q) (power_base hp d).nn t
  rw [lag_right,power_boxes,power_boxes,show q+1+d=q+d+1 by omega] at he
  rw [windowShare,windowShare]
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (boxes_pos hp _ _ _) (boxes_pos hp _ _ _)]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) p)]

end Patterns.Weighted.AxisFlow
