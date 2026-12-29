import Patterns.AxisFlowTransportFivePoly

/-!
# A lower bound for the preceding row at width five

The four binomial weights are 10, 10, 5 and 1. Keep the
factor s+q on both sides to avoid dividing the error terms.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_prefix (hs : 4 ≤ s) (q t : ℕ) :
    10*boxes 5 s q t+10*boxes 5 (s-1) q (t+1)+
      5*boxes 5 (s-2) q (t+2)+boxes 5 (s-3) q (t+3) ≤
      boxes 5 s (q+2) (t+(5-2)) := by
  have he := short_triangle (le_refl 5) hs q t
  rw [show Nat.choose 5 2=10 by decide,show Nat.choose 5 3=10 by decide,
    show Nat.choose 5 4=5 by decide,show Nat.choose 5 5=1 by decide] at he
  push_cast at he
  simpa only [one_mul] using he

theorem five_floor (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    fivePoly ((s:ℝ)+q) t ≤ ((s:ℝ)+q)*(t+1)*(t+2)*(t+3)*prevRate 5 s q t := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  have he := five_combine hx (Nat.cast_nonneg (α:=ℝ) t)
    (five_first hs hq hr t) (five_second hs hq hr t) (five_third hs hq hr t)
    (five_upper_first (by omega : 1 ≤ s) q t) (five_upper_second (by omega : 2 ≤ s) q t)
  rw [prevRate,← mul_div_assoc,le_div_iff₀ (boxes_pos (by decide : 1 ≤ 5) _ _ _)]
  exact he.trans (mul_le_mul_of_nonneg_left (five_prefix hs q t) (by positivity))

end Patterns.Weighted.AxisFlow
