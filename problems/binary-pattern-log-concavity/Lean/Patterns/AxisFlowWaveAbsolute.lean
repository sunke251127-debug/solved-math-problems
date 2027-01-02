import Patterns.AxisFlowWaveCeiling

/-!
# Absolute bounds on a marked wave

Keep a nonnegative damping factor in front
of the signal. The geometric factors in the
full integrand supply it later.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem WaveBudget.marked_bound (h : WaveBudget S Z R) (b r : ℕ) (hj : ‖J‖ ≤ 8*R) :
    ‖J*waveMark S Z b r‖ ≤ 8*((r:ℝ)+1)*waveCeiling R b r := by
  rw [norm_mul]
  linarith only [h.mark_bound b r,mul_le_mul_of_nonneg_right hj
    (norm_nonneg (waveMark S Z b r))]

theorem WaveBudget.edge_bound (h : WaveBudget S Z R) (b r : ℕ) (he : ‖M‖ ≤ 3) :
    ‖M*(waveF S Z (r+1)-(R:ℂ)*waveF S Z r)‖ ≤ 6*waveCeiling R b r := by
  rw [norm_mul]
  apply le_trans (mul_le_mul he (h.boundary_bound b r) (norm_nonneg _) (by norm_num))
  exact le_of_eq (by ring)

theorem WaveBudget.body_bound (h : WaveBudget S Z R) (b r : ℕ)
    (he : ‖M‖ ≤ 3) (hj : ‖J‖ ≤ 8*R) (hw : 0 ≤ w) (hu : w ≤ 1) (hl : w*‖H‖ ≤ L) :
    w*‖waveBody S Z b R M J H r‖ ≤ (L+6+8*((r:ℝ)+1))*waveCeiling R b r := by
  have hm := h.marked_bound b r hj
  have hb := h.edge_bound b r he
  have ha : w*‖H*waveValue S Z b r‖ ≤ L*waveCeiling R b r := by
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul hl (h.value_bound b r) (norm_nonneg _) ((by positivity : 0 ≤ w*‖H‖).trans hl)
  unfold waveBody
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (norm_add_le _ _) le_rfl) hw).trans
  rw [mul_add,mul_add,add_mul,add_mul]
  exact add_le_add (add_le_add ha ((mul_le_of_le_one_left (norm_nonneg _) hu).trans hb))
    ((mul_le_of_le_one_left (norm_nonneg _) hu).trans hm)

end Patterns.Weighted.AxisFlow
