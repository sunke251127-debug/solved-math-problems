import Patterns.AxisFlowSixEdgeGain

/-!
# Joining the six-step gain to the opposite coefficient

The offset inequality rounds down the larger time. Its
time factor then cancels the one in the six-step estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixEdge

theorem bound (hs : 4 ≤ s) (hu : 1 ≤ u) (ht : t+6 ≤ v+1) :
    (26*((s:ℝ)+1)+5)*((s:ℝ)+1)*boxes 6 (s+1) 0 t*boxes 6 (s-1) (u-1) (v+2) ≤
      ((s:ℝ)+u)^2*(boxes 6 s 1 (t+6)*boxes 6 s u v) := by
  have hx := boxes_nn 6 (s+1) 0 t
  have hy := boxes_nn 6 s u v
  have hl := mul_le_mul_of_nonneg_right (gain hs t)
    (show 0 ≤ ((s:ℝ)+u)^2*boxes 6 s u v by positivity)
  have hr := mul_le_mul_of_nonneg_right (ceiling_at (by decide : 1 ≤ 6)
    (by omega : 1 ≤ s) hu ht)
    (show 0 ≤ (26*((s:ℝ)+1)+5)*((s:ℝ)+1)*boxes 6 (s+1) 0 t by positivity)
  rw [Nat.cast_ofNat] at hr
  apply le_of_mul_le_mul_left _
    (show 0 < 6*((s:ℝ)+1)*((t+6:ℕ):ℝ)^2 by positivity)
  linarith only [hl,hr]

end SixEdge

end Patterns.Weighted.AxisFlow
