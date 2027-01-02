import Patterns.AxisFlowPivotPacePaid

/-!
# The two terms in the allowable directional ratio

The first term uses the exact placement ratio from the previous
hit coefficient. The second is shared by all pairs of the same total.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def fiveBase (k s q m t j : ℕ) :=
  scoreLift s*slotSlope k j*((m:ℝ)+1)*prevRate 5 s q t/
    (((k:ℝ)+1)*(q+1)*(q+2))

def fiveLimit (k s q m t i j : ℕ) (L : ℝ) :=
  ((i:ℝ)-j)^2*(fiveBase k s q m t j+fiveCredit k L/((i:ℝ)+j))

theorem five_base_budget (k s q m t j : ℕ) :
    ScoreBudget 5 k s q m t (scoreLift s*slotSlope k j) 0 (fiveBase k s q m t j) := by
  rw [ScoreBudget,fiveBase,zero_mul,zero_mul,add_zero]
  apply le_of_eq
  field_simp

theorem five_base_nn (hs : 1 ≤ s) (hj : j ≤ k+1) (q m t : ℕ) :
    0 ≤ fiveBase k s q m t j := by
  have hh := score_lift_pos hs
  have hp := prev_rate_pos (by decide : 1 ≤ 5) s q t
  have h₁ : 0 < slotSlope k j := lt_of_lt_of_le (by norm_num) (slot_slope_lower hj)
  unfold fiveBase
  positivity

theorem five_limit_nn (hs : 1 ≤ s) (hj : j ≤ k+1) (q m t i : ℕ) (L : ℝ) :
    0 ≤ fiveLimit k s q m t i j L :=
  mul_nonneg (sq_nonneg _) (add_nonneg (five_base_nn hs hj _ _ _)
    (div_nonneg (five_credit_nn k L) (by positivity)))

def fiveWeight (k : ℕ) (L : ℝ) (h : ℕ) := ((k:ℝ)+1)*fiveCredit k L/h

theorem five_weight_nn (k : ℕ) (L : ℝ) (h : ℕ) : 0 ≤ fiveWeight k L h :=
  div_nonneg (mul_nonneg (by positivity) (five_credit_nn _ _)) (by positivity)

def ScoreSlice.Balanced (k i j : ℕ) (L : ℝ) (S T : ScoreSlice) :=
  ((k:ℝ)+1)*S.excess T ≤
    slotSlope k j*(((i:ℝ)-j)^2/i*(S.prev*T.mid))+
      fiveWeight k L (i+j)*hitSpread i j*(S.mid*T.mid)

end Patterns.Weighted.AxisFlow
