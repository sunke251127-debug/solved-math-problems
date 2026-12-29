import Patterns.AxisFlowUlcShare

/-!
# Restoring the two different boundary weights

Apply the cross-product estimate before using the fixed-marker
length inequality. No ratio of two counts is needed in the result.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem blend_restore (hp : 1 ≤ p) (ht : t ≤ n) (hq : q ≤ s+1) (w : ℕ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : L = (1+y)*x) (hr : R ≤ (1-y)*x) :
    hitBlend p s q L n * hitBlend p s w R t ≤
      (1+y/3)*(hitBlend p s q x n * hitBlend p s w x t) := by
  simp only [blend_eval]
  refine share_adjust (mul_nonneg hx (boxes_nn _ _ _ _)) (prior_nn (boxes_nn _ _ _) _)
    (mul_nonneg hx (boxes_nn _ _ _ _)) (prior_nn (boxes_nn _ _ _) _) ?_ hy ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left (odds_cross hp ht hq w) hx]
  · rw [hl,mul_assoc]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (boxes_nn _ _ _ _)

theorem blend_shifts (hp : 2 ≤ p) (hs : 7 ≤ s) (hq : q+4 ≤ s+1)
    (hx : 0 < x) (hu : x ≤ 1) (hy : 0 ≤ y) (hl : L = (1+y)*x)
    (hr : R ≤ (1-y)*x) (t : ℕ) :
    hitBlend p s (q+4) L (p-2+(p-2+t)) * hitBlend p s q R t ≤
      (1+y/3)*shiftCost s * hitBlend p s (q+2) x (p-2+t)^2 := by
  apply (blend_restore (p:=p) (by omega) (t:=t) (n:=p-2+(p-2+t)) (by omega)
    hq q hx.le hy hl hr).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (blend_shift_bound hp hs hx hu q t) (by positivity)

end Patterns.Weighted.AxisFlow
