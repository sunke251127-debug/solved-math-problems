import Patterns.AxisFlowTransportNinePoly

/-!
# The previous-entry ratio at width nine

Use the exact first four binomial weights with the corrected moments.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem nine_prefix (hs : 4 ≤ s) (q t : ℕ) :
    36*boxes 9 s q t+84*boxes 9 (s-1) q (t+1)+
      126*boxes 9 (s-2) q (t+2)+126*boxes 9 (s-3) q (t+3) ≤
      boxes 9 s (q+2) (t+(9-2)) := by
  have he := short_triangle (by decide : 5 ≤ 9) hs q t
  rw [show Nat.choose 9 2=36 by decide,show Nat.choose 9 3=84 by decide,
    show Nat.choose 9 4=126 by decide,show Nat.choose 9 5=126 by decide] at he
  push_cast at he
  exact he

theorem nine_floor (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    ninePoly ((s:ℝ)+q) t ≤ ((t:ℝ)+1)*(t+2)*(t+3)*prevRate 9 s q t := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  have he := nine_combine hx (Nat.cast_nonneg (α:=ℝ) t)
    (nine_first (le_refl 9) hs hq hr t) (nine_second (le_refl 9) hs hq hr t)
    (nine_third (le_refl 9) hs hq hr t)
  rw [prevRate,← mul_div_assoc,le_div_iff₀ (boxes_pos (by decide : 1 ≤ 9) _ _ _)]
  exact he.trans (mul_le_mul_of_nonneg_left (nine_prefix hs q t) (by positivity))

end Patterns.Weighted.AxisFlow
