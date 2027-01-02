import Patterns.AxisFlowTransportWedgeFloor

/-!
# The lower factor thirteen fifteenths

At width five and free index sixteen the quadratic coefficient is at least
fifteen eighths. Completing one square suffices for all larger indices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem HitBase.free_floor (hf : HitBase f) (hs : 12 ≤ s) (t : ℕ) :
    15/16*(1-pileRatio f (s+4) t)^2*hitPile f (s+4) t ≤ hitPile f (s+2) t := by
  have he := hf.two_floor (s+2) t
  rw [show s+2+2=s+4 by omega] at he
  push_cast at he
  have hs' : (12:ℝ) ≤ s := by exact_mod_cast hs
  have hh := mul_le_mul_of_nonneg_right hs'
    (mul_nonneg (sq_nonneg (1-pileRatio f (s+4) t)) (hf.pile (s+4) t).le)
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)+4 by positivity)
  linarith! only [he,hh]

theorem HitBase.width_floor (hf : HitBase f) (hd : 3 ≤ d) (hs : 12 ≤ s) (t : ℕ) :
    13/15*((d:ℝ)+2)^2*hitPile f (s+4) t ≤
      (hitSquare d ⊛ hitPile f (s+4)) (d+t) := by
  apply le_trans _ (hf.shift_floor d s t)
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hc : 2 ≤ (((d:ℝ)+2)^2-1)/12 := by nlinarith
  have hm := mul_le_mul (hf.free_floor hs t) hc (by norm_num) (hf.pile _ _).le
  have hq := mul_nonneg (sq_nonneg (15*pileRatio f (s+4) t-11)) (hf.pile (s+4) t).le
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg ((d:ℝ)+2)),
    mul_nonneg (sq_nonneg ((d:ℝ)+2)) hq]

end Patterns.Weighted.AxisFlow
