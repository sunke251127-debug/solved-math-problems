import Patterns.AxisFlowUlcRatio

/-!
# Removing one free coordinate

Use the square inequality before dividing.
All denominators are positive, including
the coefficient at the first length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem HitBase.peel (h : HitBase f) (s t : ℕ) :
    ((s:ℝ)+1+pileRatio f (s+2) t)*pileRatio f (s+1) t ≤
      ((s:ℝ)+2)*pileRatio f (s+2) t := by
  have he := pile_cauchy h.nn h.pos s t
  rw [← h.ratio_loss s t] at he
  have hh : ((s:ℝ)+1)*hitPile f (s+1) t ≤
      (((s:ℝ)+2)*hitPile f (s+2) t-hitPile f (s+1) t)*(1-pileRatio f (s+1) t) := by
    apply le_of_mul_le_mul_right _ (h.pile (s+1) t)
    linarith only [he]
  rw [← h.ratio_loss (s+1) t] at hh
  apply le_of_mul_le_mul_right _ (h.pile (s+2) t)
  linarith only [hh]

theorem HitBase.ratio_step (h : HitBase f) (s t : ℕ) :
    (1-pileRatio f (s+1) t)*pileRatio f (s+1) (t+1) =
      pileRatio f s (t+1)*(1-pileRatio f (s+1) (t+1)) := by
  apply mul_right_cancel₀ (h.pile (s+1) (t+1)).ne'
  rw [mul_assoc,mul_assoc (pileRatio f s (t+1)),h.ratio_mul,h.ratio_loss s (t+1),prior,
    h.ratio_loss,h.ratio_mul,prior]

theorem HitBase.ratio_next_pos (h : HitBase f) (s t : ℕ) :
    0 < pileRatio f s (t+1) :=
  div_pos (h.pile s t) (h.pile s (t+1))

theorem HitBase.ratio_rise (h : HitBase f) (s t : ℕ) :
    ((s:ℝ)+1)*(pileRatio f (s+1) t-pileRatio f (s+2) t) ≤
      pileRatio f (s+2) t*(1-pileRatio f (s+2) t) := by
  have he := h.peel s t
  have hn := h.ratio_nn (s+2) t
  have hh := h.ratio_lt (s+1) t
  by_cases hl : pileRatio f (s+1) t ≤ pileRatio f (s+2) t
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hl)).trans
      (mul_nonneg hn (sub_nonneg.mpr hh.le))
  linarith only [he,mul_le_mul_of_nonneg_left (le_of_not_ge hl) hn]

end Patterns.Weighted.AxisFlow
