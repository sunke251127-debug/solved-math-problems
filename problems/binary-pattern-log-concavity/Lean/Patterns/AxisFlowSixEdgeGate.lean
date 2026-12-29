import Patterns.AxisFlowReverseBoundPay

/-!
# The first two missing positions at width six

At time two the rate is a ratio of a quartic and a quadratic.
Use this value as the starting point for the remaining delays.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixEdge

theorem first_rate (s q : ℕ) :
    12*scoreRate 6 s (q+1) 2 = ((s:ℝ)+q+2)*(s+q+3) := by
  rw [scoreRate,← mul_div_assoc,div_eq_iff (boxes_pos (by decide : 1 ≤ 6) _ _ _).ne',
    boxes_near (by decide : 2+2 < 6),boxes_near (by decide : 2 < 6),
    Nat.choose_symm_add (a:=s+(q+1)),Nat.choose_symm_add (a:=s+1+(q+1+1)),
    show (2:ℕ)+2=4 by decide,hit_quartic,hit_quadratic]
  push_cast
  ring

theorem short_rate (hs : 4 ≤ s) (hd : 1 ≤ d)
    (hq : q+2*d ≤ s+1) (hu : q+2*d ≤ u+1) (hv : v+2 ≤ 4*d) :
    ((s:ℝ)+q+2)*(s+q+3) ≤ (d:ℝ)^2*16*scoreRate 6 s u v := by
  have h := WindowSlope.factor (by decide : 5 ≤ 6) hs
    (by omega : q+1+2*(d-1) ≤ s) (by omega : q+1+2*(d-1) ≤ u)
    (by omega : v ≤ 2+(6-2)*(d-1))
  rw [moveFactor,Nat.cast_sub hd] at h
  norm_num at h
  have hp := score_rate_pos (by decide : 1 ≤ 6) s u v
  rw [← first_rate]
  linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hp.le]

theorem short_step (hs : k ≤ s) (hl : 1 ≤ w) (hw : w ≤ k+1)
    (hj : 2*j ≤ w) (hn : n = sliceStart 6 s w j a+(v+2)) (hd : 1 ≤ d)
    (hq : q+2*d ≤ s+1) (hu : q+2*d ≤ w-2*j+1) (hv : v+2 ≤ 4*d)
    (hs' : 4 ≤ s) :
    ((k:ℝ)+1)*((((w-2*j:ℕ):ℝ)+1)*((s:ℝ)+q+2)*(s+q+3))*(rawSlice 6 s n w j a).hi ≤
      (d:ℝ)^2*(16*((s:ℝ)+1)*(s+2))*(rawSlice 6 s n w j a).mid := by
  have he : ((k:ℝ)+1)*(((w-j:ℕ):ℝ)+1) ≤ ((s:ℝ)+1)*(s+2) := by
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact_mod_cast (show k+1 ≤ s+1 by omega)
    exact_mod_cast (show w-j+1 ≤ s+2 by omega)
  have hc := raw_hi_rate (by decide) hj hn
  have h := short_rate hs' hd hq hu hv
  have hT := raw_sound (by decide : 1 ≤ 6) (by omega : 1 ≤ s) (by omega : 1 ≤ w) n j a
  linarith only [mul_le_mul_of_nonneg_left h
      (show 0 ≤ ((k:ℝ)+1)*(((w-2*j:ℕ):ℝ)+1)*(rawSlice 6 s n w j a).hi from
        mul_nonneg (by positivity) hT.upper),
    congrArg (fun x : ℝ => (k+1:ℝ)*(d:ℝ)^2*x) hc,
    mul_le_mul_of_nonneg_right he (mul_nonneg (sq_nonneg (d:ℝ)) hT.center)]

end SixEdge

end Patterns.Weighted.AxisFlow
