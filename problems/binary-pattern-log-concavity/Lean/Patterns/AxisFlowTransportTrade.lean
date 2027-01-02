import Patterns.AxisFlowTransportFourSquare

/-!
# Trading up to four free parts for length

The one-step lower bound iterates without an error term.
We keep every rising length factor for use at the smallest lengths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem tail_trade (hs : 1 ≤ s) (p q t : ℕ) :
    (s:ℝ)*boxes p s q t ≤ ((t:ℝ)+1)*boxes p (s-1) q (t+1) := by
  have he := (trade p (s-1) q t).1
  rw [Nat.sub_add_cancel hs,Nat.cast_sub hs,Nat.cast_one,sub_add_cancel] at he
  exact he

theorem tail_trade_two (hs : 2 ≤ s) (p q t : ℕ) :
    (s:ℝ)*(s-1:ℝ)*boxes p s q t ≤ ((t:ℝ)+1)*(t+2)*boxes p (s-2) q (t+2) := by
  have he := tail_trade (by omega : 1 ≤ s-1) p q (t+1)
  rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one,Nat.cast_succ] at he
  have hx : (2:ℝ) ≤ s := by exact_mod_cast hs
  linarith! only [mul_le_mul_of_nonneg_left he (show 0 ≤ (t:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left (tail_trade (by omega : 1 ≤ s) p q t)
      (show 0 ≤ (s:ℝ)-1 by linarith)]

theorem tail_trade_three (hs : 3 ≤ s) (p q t : ℕ) :
    (s:ℝ)*(s-1:ℝ)*(s-2:ℝ)*boxes p s q t ≤
      ((t:ℝ)+1)*(t+2)*(t+3)*boxes p (s-3) q (t+3) := by
  have he := tail_trade (by omega : 1 ≤ s-2) p q (t+2)
  rw [Nat.cast_sub (by omega : 2 ≤ s),Nat.cast_add] at he
  push_cast at he
  have hx : (3:ℝ) ≤ s := by exact_mod_cast hs
  linarith! only [mul_le_mul_of_nonneg_left he (show 0 ≤ ((t:ℝ)+1)*(t+2) by positivity),
    mul_le_mul_of_nonneg_left (tail_trade_two (by omega : 2 ≤ s) p q t)
      (show 0 ≤ (s:ℝ)-2 by linarith)]

end Patterns.Weighted.AxisFlow
