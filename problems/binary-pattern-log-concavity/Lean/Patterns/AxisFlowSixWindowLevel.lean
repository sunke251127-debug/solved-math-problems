import Patterns.AxisFlowSixWindowDrop

/-!
# The four-position delay in the level and price

Four applications of the loss bound leave a gain of at least 13/20.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixWindow

theorem level (hs : 1 ≤ s) (hq : q+1 ≤ s) (ht : t+3 ≤ s+q+1) :
    windowLevel 6 (s+1) q t+13/20 ≤ windowLevel 6 (s+1) (q+2) (t+4) := by
  have hp : 1 ≤ 6 := by decide
  have hd (v : ℕ) (hv : v ≤ t+3) :
      25*(q:ℝ)*(windowShare 6 (s+1) (q+1) v-windowShare 6 (s+1) (q+1) (v+1)) ≤ 7 := by
    have he := drop_bound hs hq (show v ≤ s+(q+1) by omega)
    rw [Nat.cast_succ] at he
    linarith only [he,window_share_time hp (s+1) (q+1) (Nat.le_succ v)]
  have hl := window_share_gate hp (by omega : q-1 ≤ q+1) (s+1) t
  have hh := short_share (by omega : 1 ≤ s+1) (by omega : q+1 ≤ s+1)
    (by omega : t+4 ≤ s+1+(q+1))
  unfold windowLevel
  push_cast
  linarith only [hd t (by omega),hd (t+1) (by omega),hd (t+2) (by omega),
    hd (t+3) le_rfl,hh,
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) q)]

theorem price (hq : q+2 ≤ s) (ht : t+4 ≤ s+q+1) :
    (100*((s:ℝ)+2)-11)*windowPrice 6 (s+1) q t ≤
      100*((s:ℝ)+2)*windowPrice 6 (s+1) (q+2) (t+4) := by
  have hp : 1 ≤ 6 := by decide
  have he := window_price_delay (by decide : 2 ≤ 6) (by omega : 1 ≤ s+1) q t
  rw [Nat.cast_succ,show (6:ℕ)-2=4 by decide] at he
  have hh : windowLast 6 (s+1) (q-1) t ≤ 11/100 := by
    rw [window_last_eq hp]
    linarith only [short_share (by omega : 1 ≤ s+1) (by omega : q-1 ≤ s+1)
      (by omega : t ≤ s+1+(q-1)),mul_nonneg (box_ratio_nonneg hp (s+1+1) (q-1+1) t)
        (sub_nonneg.mpr (window_share_le 6 (s+1) (q-1) t))]
  linarith only [he,mul_le_mul_of_nonneg_left hh (window_price_pos hp (s+1) q t).le]

end SixWindow

end Patterns.Weighted.AxisFlow
