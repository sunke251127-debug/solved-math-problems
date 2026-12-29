import Patterns.AxisFlowPivotMomentScalar

/-!
# A lower bound retaining both slot counts

The useful product here is s(q+1). Using this instead of
(s+1)² keeps the difference between the two orders.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WideMoment

theorem slots (hs : 4 ≤ s) (hq : 1 ≤ q) (hy : 0 ≤ Y) :
    48*(s:ℝ)*(q+1)*(Y+2)*(Y+3) ≤ (Y+1)*poly ((s:ℝ)+q) Y := by
  by_cases h : s+q=5
  · have he : s=4 := by omega
    have hh : q=1 := by omega
    rw [he,hh]
    norm_num
    <;> linarith only [small hy]
  have hx : 6 ≤ (s:ℝ)+q := by exact_mod_cast (show 6 ≤ s+q by omega)
  apply le_trans _ (large hx hy)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [sq_nonneg ((s:ℝ)-(q+1))]

theorem rate_lower (hp : 18 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    48*((p:ℝ)-2)^2*s*(q+1) ≤ ((t:ℝ)+1)^2*prevRate p s q t := by
  have he := slots hs hq (Nat.cast_nonneg (α:=ℝ) t)
  have hf := floor_bound hp hs hq hr t
  apply le_of_mul_le_mul_right _ (show 0 < ((t:ℝ)+2)*(t+3) by positivity)
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ((p:ℝ)-2)),
    mul_le_mul_of_nonneg_left hf (show 0 ≤ (t:ℝ)+1 by positivity)]

end WideMoment

end Patterns.Weighted.AxisFlow
