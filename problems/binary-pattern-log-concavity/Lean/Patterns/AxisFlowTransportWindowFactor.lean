import Patterns.AxisFlowTransportWindowLevel

/-!
# Factoring the normalized score ratio

The two consecutive moments account for the numerator.
The free-part price adjusts the denominator back to the
coefficient with one more bounded part.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_level_pair (hp : 1 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    windowLevel p s q (t+1)*windowLevel p (s+1) q t*boxes p (s+1) q t =
      ((t:ℝ)+1)*(t+2)*boxes p (s-1) q (t+2) := by
  have he := window_level_mul hp hs q (t+1)
  rw [Nat.cast_succ,show (t:ℝ)+1+1=t+2 by ring,show t+1+1=t+2 by omega] at he
  rw [mul_assoc,window_level_mul hp (by omega : 1 ≤ s+1),Nat.add_sub_cancel]
  linarith only [congrArg (fun y : ℝ => ((t:ℝ)+1)*y) he]

theorem window_factor (hp : 1 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    windowLevel p s q (t+1)*windowLevel p (s+1) q t*windowPrice p s q t =
      ((t:ℝ)+1)*(t+2)*scoreRate p (s-1) q t := by
  rw [scoreRate,Nat.sub_add_cancel hs,← mul_div_assoc,eq_div_iff (boxes_pos hp _ _ _).ne',
    mul_assoc _ (windowPrice _ _ _ _),window_price_mul hp,window_level_pair hp hs]

end Patterns.Weighted.AxisFlow
