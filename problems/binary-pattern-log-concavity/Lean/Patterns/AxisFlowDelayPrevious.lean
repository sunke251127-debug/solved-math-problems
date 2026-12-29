import Patterns.AxisFlowDelayScalar

/-!
# A uniform lower bound for the previous-hit ratio

At width seven the coefficient of the second difference
is already four. The resulting quadratic in the adjacent
ratio has its minimum at five sixths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

theorem improved (hf : HitBase f) (hd : 5 ≤ d) (s t : ℕ) :
    9/10*((d:ℝ)+2)^2*hitPile f (s+4) t ≤
      (hitSquare d ⊛ hitPile f (s+4)) (d+t) := by
  apply le_trans _ (hf.shift_floor d s t)
  have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hc : 4 ≤ (((d:ℝ)+2)^2-1)/12 := by nlinarith
  have hm := mul_le_mul (hf.three_quarters s t) hc (by norm_num) (hf.pile _ _).le
  have hq := mul_nonneg (sq_nonneg (6*pileRatio f (s+4) t-5)) (hf.pile (s+4) t).le
  have hv := (hf.pile (s+4) t).le
  linarith only [mul_nonneg (sq_nonneg ((d:ℝ)+2)) hv,
    mul_le_mul_of_nonneg_right hm (sq_nonneg ((d:ℝ)+2)),
    mul_nonneg (sq_nonneg ((d:ℝ)+2)) hq]

theorem previous (hp : 7 ≤ p) (hs : 4 ≤ s) (q t : ℕ) :
    9/10*(p:ℝ)^2 ≤ prevRate p s q t := by
  have hp' : 1 ≤ p := by omega
  have hp2 : 2 ≤ p := by omega
  have he := improved (power_base hp' q) (by omega : 5 ≤ p-2) (s-4) t
  rw [Nat.sub_add_cancel hs,power_pile,hitSquare,Nat.sub_add_cancel hp2,
    Length.assoc,Nat.add_comm (p-2) t,
    show ((p-2:ℕ):ℝ)+2=(p:ℝ) by exact_mod_cast Nat.sub_add_cancel hp2] at he
  rw [prevRate,le_div_iff₀ (boxes_pos hp' _ _ _)]
  exact he

end SlotDelay

end Patterns.Weighted.AxisFlow
