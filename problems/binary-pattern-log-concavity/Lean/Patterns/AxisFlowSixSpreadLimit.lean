import Patterns.AxisFlowSixWindowRate

/-!
# A correction at fixed total hit count for width six

The spread term may have either sign. Its weight is constant on each fixed total, so that it can be summed using the variance bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixSpread

def credit (k : ℕ) (L : ℝ) : ℝ := max 0 (7/(L+30)-3/(2*((k:ℝ)+1)))

theorem credit_nn (k : ℕ) (L : ℝ) : 0 ≤ credit k L := le_max_left _ _

def base (k s q m t j : ℕ) :=
  scoreLift s*SlotDelay.charge k j*((m:ℝ)+1)*prevRate 6 s q t/
    (((k:ℝ)+1)*(q+1)*(q+2))

def limit (k s q m t i j : ℕ) (L : ℝ) :=
  ((i:ℝ)-j)^2*(base k s q m t j+credit k L/((i:ℝ)+j))

theorem base_budget (k s q m t j : ℕ) :
    ScoreBudget 6 k s q m t (scoreLift s*SlotDelay.charge k j) 0 (base k s q m t j) := by
  rw [ScoreBudget,base,zero_mul,zero_mul,add_zero]
  apply le_of_eq
  field_simp

theorem base_nn (hs : 1 ≤ s) (k q m t j : ℕ) :
    0 ≤ base k s q m t j := by
  have hh := score_lift_pos hs
  have hp := prev_rate_pos (by decide : 1 ≤ 6) s q t
  have h₁ : 0 < SlotDelay.charge k j := SlotDelay.charge_pos _ _
  unfold base
  positivity

theorem limit_nn (hs : 1 ≤ s) (k q m t i j : ℕ) (L : ℝ) :
    0 ≤ limit k s q m t i j L :=
  mul_nonneg (sq_nonneg _) (add_nonneg (base_nn hs k q m t j)
    (div_nonneg (credit_nn k L) (by positivity)))

def weight (k : ℕ) (L : ℝ) (h : ℕ) := ((k:ℝ)+1)*credit k L/h

theorem weight_nn (k : ℕ) (L : ℝ) (h : ℕ) : 0 ≤ weight k L h :=
  div_nonneg (mul_nonneg (by positivity) (credit_nn _ _)) (by positivity)

def Balanced (k i j : ℕ) (L : ℝ) (S T : ScoreSlice) :=
  ((k:ℝ)+1)*S.excess T ≤
    SlotDelay.charge k j*(((i:ℝ)-j)^2/i*(S.prev*T.mid))+
      weight k L (i+j)*hitSpread i j*(S.mid*T.mid)

end SixSpread

end Patterns.Weighted.AxisFlow
