import Patterns.AxisFlowWaveMarked
import Patterns.AxisFlowWaveBody

/-!
# Allowing a boundary in the polynomial bound

One extra term is needed at the front. The same
factor absorbs it before and after marking a step.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

def waveCeiling (R : ℝ) (b r : ℕ) := R^r*(1+(b:ℝ)/R)

theorem wave_floor (hr : 0 < R) (b r : ℕ) : R^r ≤ waveCeiling R b r :=
  le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

theorem wave_ceiling_pos (hr : 0 < R) (b r : ℕ) : 0 < waveCeiling R b r :=
  (pow_pos hr _).trans_le (wave_floor hr _ _)

theorem WaveBudget.value_bound (h : WaveBudget S Z R) (b r : ℕ) :
    ‖waveValue S Z b r‖ ≤ waveCeiling R b r := by
  have hr := h.pos
  unfold waveValue
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_natCast,waveCeiling,mul_add,mul_one]
  apply add_le_add (h.norm_next r)
  rw [← mul_div_assoc,le_div_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_left (h.norm_F r) (Nat.cast_nonneg (α:=ℝ) b)]

theorem WaveBudget.boundary_bound (h : WaveBudget S Z R) (b r : ℕ) :
    ‖waveF S Z (r+1)-(R:ℂ)*waveF S Z r‖ ≤ 2*waveCeiling R b r := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.pos]
  linarith only [h.norm_next r,h.norm_F r,wave_floor h.pos b r]

theorem WaveBudget.mark_bound (h : WaveBudget S Z R) (b r : ℕ) :
    R*‖waveMark S Z b r‖ ≤ ((r:ℝ)+1)*waveCeiling R b r := by
  have hr := h.pos
  unfold waveMark
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr.le).trans
  rw [norm_mul,Complex.norm_natCast,waveCeiling,mul_add,mul_add (R^r),
    mul_one,mul_add ((r:ℝ)+1)]
  apply add_le_add (h.norm_mark r)
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_left (h.norm_U r) (Nat.cast_nonneg (α:=ℝ) b),
    show 0 ≤ (b:ℝ)*R^r by positivity]

end Patterns.Weighted.AxisFlow
