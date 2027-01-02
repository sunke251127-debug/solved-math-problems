import Patterns.AxisFlowUlcOrder

/-!
# A lower bound after removing two free coordinates

The same square inequality used for the ratio
controls the mass retained after two removals.
The estimate remains valid at length zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem HitBase.two_floor (h : HitBase f) (s t : ℕ) :
    ((s:ℝ)+1)*(1-pileRatio f (s+2) t)^2*hitPile f (s+2) t ≤
      ((s:ℝ)+2)*hitPile f s t := by
  have he := pile_cauchy h.nn h.pos s t
  have hh : ((s:ℝ)+1)*hitPile f (s+1) t^2 ≤
      (s+2:ℝ)*hitPile f (s+2) t*hitPile f s t := by
    linarith only [he,mul_nonneg (h.pile (s+1) t).le (h.pile s t).le]
  rw [← h.ratio_loss (s+1) t] at hh
  apply le_of_mul_le_mul_right _ (h.pile (s+2) t)
  linarith only [hh]

theorem HitBase.six_sevenths (h : HitBase f) (hs : 5 ≤ s) (t : ℕ) :
    6/7*(1-pileRatio f (s+2) t)^2*hitPile f (s+2) t ≤ hitPile f s t := by
  have hh : (5:ℝ) ≤ s := by exact_mod_cast hs
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)+2 by positivity)
  linarith only [h.two_floor s t,mul_le_mul_of_nonneg_right hh
    (mul_nonneg (sq_nonneg (1-pileRatio f (s+2) t)) (h.pile (s+2) t).le)]

end Patterns.Weighted.AxisFlow
