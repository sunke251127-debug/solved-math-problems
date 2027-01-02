import Patterns.AxisFlowTransportWindowTriangle

/-!
# Two estimates for the last coefficient

Apply the lower estimate to the first p−1 weights and to
all p weights. Both inequalities are useful for the product.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_last_share (hp : 1 ≤ p) (s q t : ℕ) :
    ((p:ℝ)-1)*windowLast p s q t ≤ 2*windowShare p (s+1) q t := by
  have he := window_triangle (Nat.le_succ (p-1)) p s q t
  rw [Nat.cast_sub hp,Nat.cast_one,sub_add_cancel] at he
  apply le_of_mul_le_mul_right _ (boxes_pos hp (s+1) (q+1) t)
  rw [mul_assoc,mul_assoc 2,window_last_mul hp,window_ramp_mass hp]
  linarith only [he]

theorem window_last_scale (hp : 1 ≤ p) (s q t : ℕ) :
    ((p:ℝ)+1)*windowLast p s q t ≤ 2 := by
  have he := window_triangle (by omega : p ≤ p-1+1) p s q t
  apply le_of_mul_le_mul_right _ (boxes_pos hp (s+1) (q+1) t)
  rw [mul_assoc,window_last_mul hp]
  linarith only [he,window_ramp_le p s q t]

end Patterns.Weighted.AxisFlow
