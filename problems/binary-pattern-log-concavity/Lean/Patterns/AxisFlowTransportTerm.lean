import Patterns.AxisFlowTransportTrade

/-!
# Extracting a numerical term from a coefficient

A binomial lower bound and a length trade can be checked separately.
Their product bounds a single term of the triangle expansion.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem tail_trade_four (hs : 4 ≤ s) (p q t : ℕ) :
    (s:ℝ)*(s-1:ℝ)*(s-2:ℝ)*(s-3:ℝ)*boxes p s q t ≤
      ((t:ℝ)+1)*(t+2)*(t+3)*(t+4)*boxes p (s-4) q (t+4) := by
  have he := tail_trade (by omega : 1 ≤ s-3) p q (t+3)
  rw [Nat.cast_sub (by omega : 3 ≤ s),Nat.cast_add] at he
  push_cast at he
  have hx : (4:ℝ) ≤ s := by exact_mod_cast hs
  linarith! only [mul_le_mul_of_nonneg_left he (show 0 ≤ ((t:ℝ)+1)*(t+2)*(t+3) by positivity),
    mul_le_mul_of_nonneg_left (tail_trade_three (by omega : 3 ≤ s) p q t)
      (show 0 ≤ (s:ℝ)-3 by linarith)]

theorem tail_term (hu : 0 ≤ U) (hb : 0 ≤ B) (ht : 0 < L)
    (ha : X*Y ≤ U*V) (he : V*B ≤ L*C) : X*(Y/L)*B ≤ U*C := by
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ ht]
  linarith only [mul_le_mul_of_nonneg_right ha hb,mul_le_mul_of_nonneg_left he hu]

def boxScale (p s : ℕ) : ℝ := ((s:ℝ)+1)*((p:ℝ)-1)

theorem box_scale_bound (hp : 15 ≤ p) (hs : 16 ≤ s) : 238 ≤ boxScale p s := by
  have hp' : (15:ℝ) ≤ p := by exact_mod_cast hp
  have hs' : (16:ℝ) ≤ s := by exact_mod_cast hs
  unfold boxScale
  nlinarith

end Patterns.Weighted.AxisFlow
