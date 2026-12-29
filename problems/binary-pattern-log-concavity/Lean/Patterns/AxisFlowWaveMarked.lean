import Patterns.AxisFlowWaveBudget

/-!
# The same majorant after marking a step

The only extra factor in the marked bound is
linear in the index. The estimate is uniform
through the zeros of the discriminant.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem WaveBudget.next_bound (h : WaveBudget S Z R) (r : ℕ) :
    R^2*‖waveF S Z (r+1)‖ ≤ R^(r+2) := by
  rw [pow_add]
  exact (mul_le_mul_of_nonneg_left (h.norm_next r) (sq_nonneg R)).trans_eq (mul_comm _ _)

theorem WaveBudget.norm_U (h : WaveBudget S Z R) (r : ℕ) :
    R^2*‖waveU S Z r‖ ≤ r*R^r := by
  have hr := h.pos
  induction r using Nat.twoStepInduction with
  | zero => simp [waveU]
  | one => simp [waveU,hr.le]
  | more j ih ih' =>
    rw [waveU_step]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg R))
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add (norm_add_le _ _) le_rfl) (sq_nonneg R))
    rw [norm_mul,norm_mul]
    push_cast at ih' ⊢
    linarith only [h.next_bound j,mul_le_mul_of_nonneg_left ih' (norm_nonneg S),
      mul_le_mul_of_nonneg_left ih (norm_nonneg Z),
      mul_le_mul_of_nonneg_left (h.power j) (show 0 ≤ (j:ℝ)+1 by positivity),
      show 0 ≤ ‖Z‖*R^j by positivity]

theorem WaveBudget.norm_mark (h : WaveBudget S Z R) (r : ℕ) :
    R*‖waveU S Z (r+1)‖ ≤ ((r:ℝ)+1)*R^r := by
  apply le_of_mul_le_mul_left _ h.pos
  have ht := h.norm_U (r+1)
  rw [Nat.cast_add,Nat.cast_one,pow_succ R r] at ht
  linarith only [ht]

end Patterns.Weighted.AxisFlow
