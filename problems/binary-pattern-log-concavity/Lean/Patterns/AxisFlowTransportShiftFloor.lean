import Patterns.AxisFlowTransportShiftExcess

/-!
# A uniform lower bound for the previous entry

Using three quarters of the squared loss is enough for all free
orders at least four. The quadratic is minimized when the ratio
is two thirds.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem HitBase.three_quarters (hf : HitBase f) (s t : ℕ) :
    3/4*(1-pileRatio f (s+4) t)^2*hitPile f (s+4) t ≤ hitPile f (s+2) t := by
  have he := hf.two_floor (s+2) t
  rw [show s+2+2=s+4 by omega] at he
  push_cast at he
  have hh := mul_nonneg (Nat.cast_nonneg (α:=ℝ) s)
    (mul_nonneg (sq_nonneg (1-pileRatio f (s+4) t)) (hf.pile (s+4) t).le)
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)+4 by positivity)
  linarith! only [he,hh]

theorem HitBase.shifted_width (hf : HitBase f) (hd : 3 ≤ d) (s t : ℕ) :
    5/6*((d:ℝ)+2)^2*hitPile f (s+4) t ≤
      (hitSquare d ⊛ hitPile f (s+4)) (d+t) := by
  apply le_trans _ (hf.shift_floor d s t)
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hc : 2 ≤ (((d:ℝ)+2)^2-1)/12 := by nlinarith
  have hm := mul_le_mul (hf.three_quarters s t) hc (by norm_num) (hf.pile _ _).le
  have hq := mul_nonneg (sq_nonneg (3*pileRatio f (s+4) t-2)) (hf.pile (s+4) t).le
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg ((d:ℝ)+2)),
    mul_nonneg (sq_nonneg ((d:ℝ)+2)) hq]

theorem shift_previous (hp : 5 ≤ p) (hs : 4 ≤ s) (q t : ℕ) :
    5/6*(p:ℝ)^2 ≤ prevRate p s q t := by
  have hp' : 1 ≤ p := by omega
  have hp2 : 2 ≤ p := by omega
  have he := (power_base hp' q).shifted_width (by omega : 3 ≤ p-2) (s-4) t
  rw [Nat.sub_add_cancel hs,power_pile,hitSquare,Nat.sub_add_cancel hp2,
    Length.assoc,Nat.add_comm (p-2) t,
    show ((p-2:ℕ):ℝ)+2=(p:ℝ) by exact_mod_cast Nat.sub_add_cancel hp2] at he
  rw [prevRate,le_div_iff₀ (boxes_pos hp' _ _ _)]
  exact he

end Patterns.Weighted.AxisFlow
