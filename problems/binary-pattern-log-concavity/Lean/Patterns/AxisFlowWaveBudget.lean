import Patterns.AxisFlowWavePoly

/-!
# Majorizing the tiling recurrence

One real number controls both tile weights.
With this normalization even a repeated root
satisfies the bound at every index.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

structure WaveBudget (S Z : ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  le : ‖S‖*R+‖Z‖ ≤ R^2

theorem WaveBudget.step (h : WaveBudget S Z R) : ‖S‖ ≤ R := by
  apply le_of_mul_le_mul_right _ h.pos
  linarith only [h.le,norm_nonneg Z]

theorem WaveBudget.power (h : WaveBudget S Z R) (r : ℕ) :
    ‖S‖*R^(r+1)+‖Z‖*R^r ≤ R^(r+2) := by
  rw [pow_succ,pow_add R r 2]
  linarith only [mul_le_mul_of_nonneg_right h.le (pow_nonneg h.pos.le r)]

theorem WaveBudget.norm_F (h : WaveBudget S Z R) (r : ℕ) : R*‖waveF S Z r‖ ≤ R^r := by
  have hr := h.pos
  induction r using Nat.twoStepInduction with
  | zero => simp [waveF]
  | one => simp [waveF]
  | more j ih ih' =>
    rw [waveF_step]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr.le)
    rw [norm_mul,norm_mul]
    linarith only [h.power j,mul_le_mul_of_nonneg_left ih' (norm_nonneg S),
      mul_le_mul_of_nonneg_left ih (norm_nonneg Z)]

theorem WaveBudget.norm_next (h : WaveBudget S Z R) (r : ℕ) :
    ‖waveF S Z (r+1)‖ ≤ R^r := by
  apply le_of_mul_le_mul_left _ h.pos
  rw [← pow_succ']
  exact h.norm_F _

end Patterns.Weighted.AxisFlow
