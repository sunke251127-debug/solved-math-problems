import Patterns.AxisFlowSevenPace

/-!
# Retaining one position for neighboring indices

For neighboring indices the available delay is four.
Use the normalized comparison over five steps and then
recover the extra position with the one-step bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem unit_factor (hs : 4 ≤ s) (hq : q+2 ≤ s) (hw : q+2 ≤ u)
    (hv : v ≤ t+4) :
    scoreRate 7 s q t ≤
      ((((t:ℝ)+5)*(t+6)*pace s)/(((t:ℝ)+1)*(t+2)))*scoreRate 7 s u v := by
  have hp : 1 ≤ 7 := by decide
  have he := WindowSlope.once (by decide : 5 ≤ 7) hs hq t
  rw [show (7:ℕ)-2=5 by decide] at he
  have hh := rate_step s (q+2) (t+4)
  rw [show t+4+1=t+5 by omega] at hh
  push_cast at he hh
  have h₁ := score_rate_falls hp s (q+2) hv
  have h₂ := score_rate_gates hp s (q+2) (u-(q+2)) v
  rw [Nat.add_sub_of_le hw] at h₂
  have hx := pace_pos s
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [he,hh,mul_le_mul_of_nonneg_left (h₁.trans h₂)
    (show 0 ≤ ((t:ℝ)+5)*(t+6)*pace s by positivity)]

end Seven

end Patterns.Weighted.AxisFlow
