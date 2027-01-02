import Patterns.AxisFlowTransportTenPoly

/-!
# Recovering the width ten ratio

The binomial coefficients are 45, 120, 210 and 252.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem ten_prefix (hs : 4 ≤ s) (q t : ℕ) :
    45*boxes 10 s q t+120*boxes 10 (s-1) q (t+1)+
      210*boxes 10 (s-2) q (t+2)+252*boxes 10 (s-3) q (t+3) ≤
      boxes 10 s (q+2) (t+(10-2)) := by
  have he := short_triangle (by decide : 5 ≤ 10) hs q t
  rw [show Nat.choose 10 2=45 by decide,show Nat.choose 10 3=120 by decide,
    show Nat.choose 10 4=210 by decide,show Nat.choose 10 5=252 by decide] at he
  push_cast at he
  exact he

theorem ten_floor (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    tenPoly ((s:ℝ)+q) t ≤ ((t:ℝ)+1)*(t+2)*(t+3)*prevRate 10 s q t := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  have he := ten_combine hx (Nat.cast_nonneg (α:=ℝ) t)
    (moment_first (le_refl 10) hs hq hr t) (moment_second (le_refl 10) hs hq hr t)
    (moment_third (le_refl 10) hs hq hr t)
  rw [prevRate,← mul_div_assoc,le_div_iff₀ (boxes_pos (by decide : 1 ≤ 10) _ _ _)]
  exact he.trans (mul_le_mul_of_nonneg_left (ten_prefix hs q t) (by positivity))

end Patterns.Weighted.AxisFlow
