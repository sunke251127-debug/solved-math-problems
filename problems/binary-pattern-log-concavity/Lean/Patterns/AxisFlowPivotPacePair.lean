import Patterns.AxisFlowPivotPace

/-!
# Two units of residual length in a single row

The product of the two one-step inequalities gives a simple
rational majorant for the ratio after two units of length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def fiveDrop (s t : ℕ) := fivePace s^2*(t:ℝ)/((t:ℝ)+4)

theorem five_drop_nn (s t : ℕ) : 0 ≤ fiveDrop s t := by unfold fiveDrop; positivity

theorem five_rate_pair (s q t : ℕ) :
    scoreRate 5 s q (t+2) ≤ fiveDrop s (t+2)*scoreRate 5 s q t := by
  have hh := five_rate_step s q (t+1)
  rw [Nat.cast_succ,show t+1+1=t+2 by omega] at hh
  have ht : ((t:ℝ)+3)*(t+4)*scoreRate 5 s q (t+2) ≤
      fivePace s^2*(((t:ℝ)+1)*(t+2)*scoreRate 5 s q t) := by
    linarith only [hh,mul_le_mul_of_nonneg_left (five_rate_step s q t) (five_pace_pos s).le]
  have hp := (score_rate_pos (by decide : 1 ≤ 5) s q t).le
  rw [fiveDrop,Nat.cast_add]
  push_cast
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < ((t:ℝ)+3)*(t+4) by positivity)
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ (t:ℝ)+2+4 by positivity),
    show 0 ≤ fivePace s^2*((t:ℝ)+2)*scoreRate 5 s q t by positivity]

theorem five_pace_square (s : ℕ) :
    fivePace s^2 ≤ 1+2/(3*(s:ℝ)+3) := by
  unfold fivePace
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem five_drop_bound (s t : ℕ) :
    fiveDrop s t ≤ 1-4/((t:ℝ)+4)+2/(3*(s:ℝ)+3) := by
  have hx : (t:ℝ)/((t:ℝ)+4) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hh : (t:ℝ)/((t:ℝ)+4) = 1-4/((t:ℝ)+4) := by field_simp; ring
  rw [fiveDrop,mul_div_assoc,← hh]
  linarith only [mul_le_mul_of_nonneg_right (five_pace_square s)
    (show 0 ≤ (t:ℝ)/((t:ℝ)+4) by positivity),
    mul_le_mul_of_nonneg_left hx (show 0 ≤ 2/(3*(s:ℝ)+3) by positivity)]

end Patterns.Weighted.AxisFlow
