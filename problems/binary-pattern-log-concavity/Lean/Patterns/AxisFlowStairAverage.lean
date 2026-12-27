import Patterns.AxisFlowStairQuad

/-!
# Averaging the quadratic along two ordinary steps

The quadratic at the mean contributes a negative term
linear in p. Each uniform step contributes its variance.
Twice the variance pays for the loss from width 24 on.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n a b c d i j s r q u v k h t : ℕ} {x y z w e : ℝ} {f g : ℕ → ℝ}

theorem curve_sum (p t : ℕ) (x : ℝ) :
    12*(∑ i ∈ range t, pinCurve p (x-i-1)) =
      (t:ℝ)*(12*pinCurve p (x-((t:ℝ)+1)/2)+((t:ℝ)^2-1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,mul_add,ih]
    unfold pinCurve
    push_cast
    ring

theorem curve_pair (p : ℕ) :
    12*(∑ j ∈ range p, ∑ i ∈ range p, pinCurve p ((p:ℝ)-j-1-i-1)) =
      2*(p:ℝ)^2*((p:ℝ)^2-24*p+11) := by
  rw [mul_sum]
  have ht (j : ℕ) : (p:ℝ)-j-1-((p:ℝ)+1)/2 = (p:ℝ)-((p:ℝ)+1)/2-j-1 := by ring
  simp only [curve_sum,ht]
  rw [← mul_sum,sum_add_distrib,← mul_sum,curve_sum,sum_const,card_range,nsmul_eq_mul]
  unfold pinCurve
  ring

theorem curve_pair_nn (hp : 24 ≤ p) :
    0 ≤ ∑ j ∈ range p, ∑ i ∈ range p, pinCurve p ((p:ℝ)-j-1-i-1) := by
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 12 by norm_num)
  rw [curve_pair]
  have hh : (24:ℝ) ≤ p := by exact_mod_cast hp
  apply mul_nonneg (by positivity)
  linarith only [mul_nonneg (sub_nonneg.mpr hh) (by positivity : 0 ≤ (p:ℝ))]

end Patterns.Weighted.AxisFlow
