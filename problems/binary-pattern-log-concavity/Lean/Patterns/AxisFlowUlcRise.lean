import Patterns.AxisFlowUlcPeel

/-!
# A square bound on the change in the backward ratio

An adjacent length changes a ratio by at most
the squared unused fraction divided by the order.
The ratio is monotone, so the initial unused
fraction also bounds a block of consecutive moves.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem HitBase.ratio_next (h : HitBase f) (s t : ℕ) :
    ((s:ℝ)+2)*(pileRatio f (s+2) (t+1)-pileRatio f (s+2) t) ≤
      (1-pileRatio f (s+2) t)^2 := by
  let u := pileRatio f (s+2) t
  let v := pileRatio f (s+2) (t+1)
  have he := h.peel s (t+1)
  have hl : u ≤ v := h.ratio_mono _ (Nat.le_succ _)
  have hm : u < 1 := h.ratio_lt _ _
  have hn : v < 1 := h.ratio_lt _ _
  have hw : (1-u)*((s:ℝ)+1+v) ≤ ((s:ℝ)+2)*(1-v) := by
    apply le_of_mul_le_mul_right _ (show 0 < v from h.ratio_next_pos _ _)
    have hh : (1-u)*v = pileRatio f (s+1) (t+1)*(1-v) := h.ratio_step (s+1) t
    change ((s:ℝ)+1+v)*pileRatio f (s+1) (t+1) ≤ ((s:ℝ)+2)*v at he
    linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hn.le),
      congrArg (fun w => ((s:ℝ)+1+v)*w) hh]
  change ((s:ℝ)+2)*(v-u) ≤ (1-u)^2
  linarith only [hw,mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr hl)]

theorem HitBase.ratio_block (h : HitBase f) (s t d : ℕ) :
    ((s:ℝ)+2)*(pileRatio f (s+2) (t+d)-pileRatio f (s+2) t) ≤
      (d:ℝ)*(1-pileRatio f (s+2) t)^2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he := h.ratio_mono (s+2) (Nat.le_add_right t d)
    have hl := pow_le_pow_left₀ (sub_nonneg.mpr (h.ratio_lt (s+1) (t+d)).le)
      (sub_le_sub_left he 1) 2
    rw [← Nat.add_assoc,Nat.cast_succ]
    linarith only [ih,h.ratio_next s (t+d),hl]

end Patterns.Weighted.AxisFlow
