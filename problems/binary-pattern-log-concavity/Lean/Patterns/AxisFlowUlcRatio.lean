import Patterns.AxisFlowUlcKernel

/-!
# Backward ratios for consecutive free lengths

The normalized difference from the preceding
order is exactly one minus the backward ratio.
The ratio is nondecreasing along the length axis.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def pileRatio (f : Coeffs) (s t : ℕ) := prior (hitPile f s) t / hitPile f s t

theorem HitBase.ratio_mul (h : HitBase f) (s t : ℕ) :
    pileRatio f s t*hitPile f s t = prior (hitPile f s) t :=
  div_mul_cancel₀ _ (h.pile s t).ne'

theorem HitBase.ratio_loss (h : HitBase f) (s t : ℕ) :
    (1-pileRatio f (s+1) t)*hitPile f (s+1) t = hitPile f s t := by
  rw [sub_mul,one_mul,h.ratio_mul]
  linarith only [pile_prior f s t]

theorem HitBase.ratio_nn (h : HitBase f) (s t : ℕ) : 0 ≤ pileRatio f s t :=
  div_nonneg ((h.smooth s).kernel.nn t) (h.pile s t).le

theorem HitBase.ratio_lt (h : HitBase f) (s t : ℕ) : pileRatio f (s+1) t < 1 := by
  have hh : 0 < (1-pileRatio f (s+1) t)*hitPile f (s+1) t := by
    rw [h.ratio_loss]
    exact h.pile s t
  exact sub_pos.mp (pos_of_mul_pos_left hh (h.pile _ _).le)

theorem HitBase.ratio_mono (h : HitBase f) (s : ℕ) : Monotone (pileRatio f s) := by
  intro i j hij
  rw [pileRatio,pileRatio,div_le_div_iff₀ (h.pile s i) (h.pile s j),
    mul_comm _ (hitPile f s i)]
  exact (h.smooth s).kernel.cross i j 1 hij

end Patterns.Weighted.AxisFlow
