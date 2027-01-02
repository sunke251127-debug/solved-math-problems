import Patterns.AxisFlowUlcRise

/-!
# Two free coordinates and a block of shifts

Removing two coordinates changes the backward
ratio by at most twice u(1-u) divided by the
new order. A subsequent block costs a squared
unused fraction for each forward shift.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem HitBase.ratio_prev (h : HitBase f) (s t : ℕ) :
    pileRatio f (s+1) t ≤ pileRatio f s t := by
  cases t with
  | zero => simp [pileRatio,prior]
  | succ t =>
    apply le_of_mul_le_mul_right _ (sub_pos.mpr (h.ratio_lt s (t+1)))
    linarith only [h.ratio_step s t,
      mul_le_mul_of_nonneg_right (h.ratio_mono (s+1) (Nat.le_succ t))
        (h.ratio_nn (s+1) (t+1))]

theorem HitBase.peel_two (h : HitBase f) (s t : ℕ) :
    ((s:ℝ)+1)*(pileRatio f (s+1) t-pileRatio f (s+3) t) ≤
      2*pileRatio f (s+3) t*(1-pileRatio f (s+3) t) := by
  let u := pileRatio f (s+3) t
  let v := pileRatio f (s+2) t
  let w := pileRatio f (s+1) t
  have hv : ((s:ℝ)+2+u)*v ≤ ((s:ℝ)+3)*u := by
    have he := h.peel (s+1) t
    rw [Nat.cast_succ] at he
    unfold v u
    linarith! only [he]
  have hw : ((s:ℝ)+1+v)*w ≤ ((s:ℝ)+2)*v := h.peel s t
  have he : ((s:ℝ)+1+2*u)*w ≤ ((s:ℝ)+3)*u := by
    have hh : w < 1 := h.ratio_lt _ _
    have hn : 0 ≤ u := h.ratio_nn _ _
    apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)+2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ (s:ℝ)+2+u by positivity),
      mul_le_mul_of_nonneg_right hv (show 0 ≤ (s:ℝ)+2-w by linarith [Nat.cast_nonneg (α:=ℝ) s])]
  have hl : u ≤ w := (h.ratio_prev (s+2) t).trans (h.ratio_prev (s+1) t)
  change ((s:ℝ)+1)*(w-u) ≤ 2*u*(1-u)
  linarith only [he,mul_le_mul_of_nonneg_left hl (show 0 ≤ u from h.ratio_nn _ _)]

theorem HitBase.peel_block (h : HitBase f) (s t d : ℕ) :
    ((s:ℝ)+2)*(pileRatio f (s+2) (t+d)-pileRatio f (s+4) t) ≤
      2*pileRatio f (s+4) t*(1-pileRatio f (s+4) t)+
        (d:ℝ)*(1-pileRatio f (s+4) t)^2 := by
  have he := h.peel_two (s+1) t
  rw [Nat.cast_succ] at he
  have hl := (h.ratio_prev (s+3) t).trans (h.ratio_prev (s+2) t)
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr (h.ratio_lt (s+1) t).le)
    (sub_le_sub_left hl 1) 2
  linarith! only [he,h.ratio_block s t d,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)]

end Patterns.Weighted.AxisFlow
