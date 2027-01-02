import Patterns.AxisFlowPivotFiveLongPay

/-!
# A bound on the ratio before the midpoint

Up to half the free count, the last entry of a block of five
accounts for at most a tenth of its normalized mass. The moment
identity then gives a linear constraint on the adjacent ratio.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace FiveMoment

theorem early_share (hs : 1 ≤ s) (ht : 2*t ≤ s) (q : ℕ) :
    9/10 ≤ windowShare 5 s q t := by
  have hp : 1 ≤ 5 := by decide
  have hm := window_share_mul hp s q t
  norm_num at hm
  have hx : 2*(t:ℝ) ≤ s := by exact_mod_cast ht
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  apply le_of_mul_le_mul_right _ (boxes_pos hp s (q+1) t)
  rw [hm]
  apply le_of_mul_le_mul_left _ hs'
  linarith only [endpoint s q t,mul_le_mul_of_nonneg_right hx (boxes_nn 5 s (q+1) t)]

theorem early_ratio (hs : 1 ≤ s) (ht : 2*t ≤ s) (q : ℕ) :
    9*(q:ℝ)*boxRatio 5 s q t ≤ 5*s*(1-3*boxRatio 5 s q t) := by
  have hp : 1 ≤ 5 := by decide
  let x := boxRatio 5 s q t
  have hl : (s:ℝ)+9/10*q ≤ windowLevel 5 s q (t-1) := by
    unfold windowLevel
    linarith only [mul_le_mul_of_nonneg_left (early_share hs (by omega : 2*(t-1) ≤ s) (q-1))
      (Nat.cast_nonneg (α:=ℝ) q)]
  have he : (windowLevel 5 s q (t-1)+t)*x=t := by
    have hb : (1-x)*boxes 5 s q t = boxes 5 (s-1) q t := by
      simpa only [Nat.sub_add_cancel hs] using box_loss_mul hp (s-1) q t
    apply mul_right_cancel₀ (boxes_pos hp s q t).ne'
    linarith only [window_level_fraction hp hs q t,
      congrArg (fun y => (windowLevel 5 s q (t-1)+t)*y) hb]
  have hx : 0 ≤ x := box_ratio_nonneg hp _ _ _
  have hu : x < 1 := box_ratio_below hp hs _ _
  have hh : 2*(t:ℝ) ≤ s := by exact_mod_cast ht
  change 9*(q:ℝ)*x ≤ 5*s*(1-3*x)
  linarith only [he,mul_le_mul_of_nonneg_right hl hx,
    mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hu.le)]

end FiveMoment

end Patterns.Weighted.AxisFlow
