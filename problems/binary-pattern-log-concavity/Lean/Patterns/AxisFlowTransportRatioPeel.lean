import Patterns.AxisFlowTransportRatioSpan

/-!
# Peeling a free part after a time increment

Bound the unused fraction by its value one step earlier after
removing one free part. The cost depends only on the free order.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem box_ratio_peel (hp : 1 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    (s:ℝ)*(1-boxRatio p (s+1) q (t+1)) ≤
      ((s:ℝ)+1)*(1-boxRatio p s q t) := by
  have hm := box_ratio_mono hp (s+1) q (Nat.le_succ t)
  have hb := box_ratio_below hp (by omega : 1 ≤ s+1) q t
  have hc := box_ratio_below hp hs q t
  have hd := (power_base hp q).peel (s-1) t
  rw [Nat.sub_add_cancel hs,show s-1+2=s+1 by omega,Nat.cast_sub hs,Nat.cast_one] at hd
  change ((s:ℝ)-1+1+boxRatio p (s+1) q t)*boxRatio p s q t ≤
    ((s:ℝ)-1+2)*boxRatio p (s+1) q t at hd
  linarith only [hd,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) s),
    mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hc.le)]

end Patterns.Weighted.AxisFlow
