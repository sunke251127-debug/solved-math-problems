import Patterns.AxisFlowTransportFloorConstant

/-!
# Uniform lower bound for the preceding-hit rate

Increasing the number of bounded parts by two gives a gain proportional
to the square of their common width. No upper bound on the residual length is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem prev_rate_pos (hp : 1 ≤ p) (s q t : ℕ) : 0 < prevRate p s q t :=
  div_pos (boxes_pos hp _ _ _) (boxes_pos hp _ _ _)

theorem prev_rate_floor (hp : 5 ≤ p) (hs : 16 ≤ s) (q t : ℕ) :
    13/15*(p:ℝ)^2 ≤ prevRate p s q t := by
  have hp' : 1 ≤ p := by omega
  have hp2 : 2 ≤ p := by omega
  have hs4 : 4 ≤ s := by omega
  have he := (power_base hp' q).width_floor (by omega : 3 ≤ p-2) (by omega : 12 ≤ s-4) t
  rw [Nat.sub_add_cancel hs4,power_pile,hitSquare,Nat.sub_add_cancel hp2,
    Length.assoc,Nat.add_comm (p-2) t,
    show ((p-2:ℕ):ℝ)+2=(p:ℝ) by exact_mod_cast Nat.sub_add_cancel hp2] at he
  rw [prevRate,le_div_iff₀ (boxes_pos hp' _ _ _)]
  exact he

end Patterns.Weighted.AxisFlow
