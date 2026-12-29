import Patterns.AxisFlowTransportFiveSteps

/-!
# Moving the later losses to the first coefficient

The ordinary upper estimates suffice for the terms multiplying
the second and third losses.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_upper_first (hs : 1 ≤ s) (q t : ℕ) :
    ((t:ℝ)+1)*boxes 5 (s-1) q (t+1) ≤ ((s:ℝ)+q)*boxes 5 s q t := by
  have he := (trade 5 (s-1) q t).2
  rw [Nat.sub_add_cancel hs,Nat.cast_sub hs,Nat.cast_one,show (s:ℝ)-1+q+1=s+q by ring] at he
  exact he

theorem five_upper_second (hs : 2 ≤ s) (q t : ℕ) :
    ((t:ℝ)+1)*(t+2)*boxes 5 (s-2) q (t+2) ≤
      ((s:ℝ)+q)*((s:ℝ)+q-1)*boxes 5 s q t := by
  have he := (double_trade 5 (s-2) q t).2
  rw [Nat.sub_add_cancel hs,Nat.cast_sub hs] at he
  push_cast at he
  linarith only [he]

end Patterns.Weighted.AxisFlow
