import Patterns.AxisFlowTransportEndpointBound

/-!
# An affine loss bound for a bounded part

The tangent at one third bounds z/(1+z) by (1+9z)/16.
Its numerator after clearing the denominator is a single square.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem fraction_tangent (hx : 0 < X) (hy : 0 ≤ Y) (hb : 0 ≤ B)
    (he : (X+Y)*C ≤ Y*B) : 16*X*C ≤ (X+9*Y)*B := by
  apply le_of_mul_le_mul_left _ (show 0 < X+Y by positivity)
  linarith only [mul_le_mul_of_nonneg_left he hx.le,
    mul_nonneg (sq_nonneg (X-3*Y)) hb]

theorem endpoint_tangent (hp : 2 ≤ p) (hs : 1 ≤ s) (hq : 1 ≤ q) (t : ℕ) :
    16*(((p:ℝ)-1)*s)*((p:ℝ)*hitLag (p-1) (boxes p s (q-1)) t) ≤
      (((p:ℝ)-1)*s+18*t)*boxes p s q t := by
  have hh := endpoint_bound (by omega : 1 ≤ p) s (q-1) t
  rw [Nat.sub_add_cancel hq] at hh
  have hx : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
  have hy : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have he := fraction_tangent (mul_pos hx hy) (by positivity : 0 ≤ 2*(t:ℝ))
    (boxes_nn p s q t)
    (show (((p:ℝ)-1)*s+2*t)*((p:ℝ)*hitLag (p-1) (boxes p s (q-1)) t) ≤
      2*(t:ℝ)*boxes p s q t by linarith only [hh])
  linarith only [he]

theorem bounded_trade (hp : 2 ≤ p) (hs : 1 ≤ s) (hq : 1 ≤ q)
    (ha : 9*(q:ℝ) ≤ 8*A*((p:ℝ)-1)*s) (t : ℕ) :
    ((s:ℝ)+15/16*q-A*t)*boxes p s q t ≤ ((t:ℝ)+1)*boxes p (s-1) q (t+1) := by
  have hx : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
  have hy : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  rw [boxes_step_moment (by omega : 1 ≤ p) hs]
  apply le_of_mul_le_mul_left _ (mul_pos hx hy)
  linarith only [mul_le_mul_of_nonneg_left (endpoint_tangent hp hs hq t)
      (Nat.cast_nonneg (α:=ℝ) q),
    mul_le_mul_of_nonneg_right ha (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (boxes_nn p s q t))]

end Patterns.Weighted.AxisFlow
