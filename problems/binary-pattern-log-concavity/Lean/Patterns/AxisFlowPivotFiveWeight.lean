import Patterns.AxisFlowPivotFiveSmall

/-!
# A weighted bound for the geometric ramp

The factor q is important here. A quartic inequality uses the
joint constraint on the number of bounded variables and the
adjacent ratio. This avoids a worst-case bound independent of q.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace FiveMoment

theorem early_geom (hx : 0 ≤ x) (hu : 3*x ≤ 1) :
    1000*(1-x)*x^2*(1-3*x) ≤ 9*windowGeometric 4 x := by
  simp only [windowGeometric,sum_range_succ,sum_range_zero]
  push_cast
  have hh : 0 ≤ (x-3/16)^2*x*(2911-3000*x) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hx) (by linarith only [hu])
  linarith only [hh,sq_nonneg (x-3/16),hu]

theorem early_weight (hs : 1 ≤ s) (ht : 2*t ≤ s) (q : ℕ) :
    200*(q:ℝ)*(1-boxRatio 5 s q t)*boxRatio 5 s q t^3 ≤
      (s:ℝ)*windowGeometric 4 (boxRatio 5 s q t) := by
  have hp : 1 ≤ 5 := by decide
  let x := boxRatio 5 s q t
  have hx : 0 ≤ x := box_ratio_nonneg hp _ _ _
  have he : 9*(q:ℝ)*x ≤ 5*s*(1-3*x) := early_ratio hs ht q
  have hu : 3*x ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ) by exact_mod_cast (by omega : 0 < s))
    linarith only [he,mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) hx]
  change 200*(q:ℝ)*(1-x)*x^3 ≤ (s:ℝ)*windowGeometric 4 x
  linarith only [mul_le_mul_of_nonneg_right he
    (show 0 ≤ (1-x)*x^2 from mul_nonneg (by linarith only [hu]) (sq_nonneg _)),
    mul_le_mul_of_nonneg_left (early_geom hx hu) (Nat.cast_nonneg (α:=ℝ) s)]

end FiveMoment

end Patterns.Weighted.AxisFlow
