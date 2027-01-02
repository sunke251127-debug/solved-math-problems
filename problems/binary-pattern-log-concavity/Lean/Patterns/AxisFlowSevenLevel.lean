import Patterns.AxisFlowSevenDrop

/-!
# Two new gates compensate for five steps

Compare shares at the larger gate count before moving in time.
This gives enough room at the right endpoint for the fifth step.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem level (hs : 1 ≤ s) (hq : q+1 ≤ s) (ht : t+4 ≤ s+q+1) :
    windowLevel 7 (s+1) q t+9/10 ≤ windowLevel 7 (s+1) (q+2) (t+5) := by
  have hp : 1 ≤ 7 := by decide
  have hd (v : ℕ) (hv : v ≤ t+4) :
      16*(q:ℝ)*(windowShare 7 (s+1) (q+1) v-windowShare 7 (s+1) (q+1) (v+1)) ≤ 3 := by
    have he := drop_bound hs hq (show v ≤ s+(q+1) by omega)
    rw [Nat.cast_succ] at he
    linarith only [he,window_share_time hp (s+1) (q+1) (Nat.le_succ v)]
  have hl := window_share_gate hp (by omega : q-1 ≤ q+1) (s+1) t
  have hh := short_share (by omega : 1 ≤ s+1) (by omega : q+1 ≤ s+1)
    (by omega : t+5 ≤ s+1+(q+1))
  unfold windowLevel
  push_cast
  linarith only [hd t (by omega),hd (t+1) (by omega),hd (t+2) (by omega),
    hd (t+3) (by omega),hd (t+4) le_rfl,hh,
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) q)]

theorem price (hq : q+2 ≤ s) (ht : t+5 ≤ s+q+1) :
    (10*((s:ℝ)+2)-1)*windowPrice 7 (s+1) q t ≤
      10*((s:ℝ)+2)*windowPrice 7 (s+1) (q+2) (t+5) := by
  have hp : 1 ≤ 7 := by decide
  have he := window_price_delay (by decide : 2 ≤ 7) (by omega : 1 ≤ s+1) q t
  rw [Nat.cast_succ,show (7:ℕ)-2=5 by decide] at he
  have hh : windowLast 7 (s+1) (q-1) t ≤ 1/10 := by
    rw [window_last_eq hp]
    linarith only [short_share (by omega : 1 ≤ s+1) (by omega : q-1 ≤ s+1)
      (by omega : t ≤ s+1+(q-1)),mul_nonneg (box_ratio_nonneg hp (s+1+1) (q-1+1) t)
        (sub_nonneg.mpr (window_share_le 7 (s+1) (q-1) t))]
  linarith only [he,mul_le_mul_of_nonneg_left hh (window_price_pos hp (s+1) q t).le]

end Seven

end Patterns.Weighted.AxisFlow
