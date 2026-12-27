import Patterns.AxisBandLog
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The loss derivative with respect to log weight

On the reciprocal axis the denominator increases and the
logarithmic derivative decreases. Together they give strict
growth in the original weight, including score one.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Slope Switch Filter Topology

variable {t u : ℝ}

def response (m : ℕ) (t : ℝ) : ℝ :=
  (t + 2 * logSum m t⁻¹) / (odd t⁻¹ m)^2

theorem response_pos (ht : 0 < t) (m : ℕ) : 0 < response m t :=
  div_pos (add_pos_of_pos_of_nonneg ht
    (mul_nonneg (by norm_num) (logSum_nonneg (inv_pos.mpr ht).le m)))
    (sq_pos_of_pos (odd_pos (inv_pos.mpr ht).le m))

theorem response_strict (ht : 0 < t) (h : t < u) (m : ℕ) :
    response m t < response m u := by
  have hu := ht.trans h
  have hx := (inv_pos.mpr hu).le
  have he : u⁻¹ ≤ t⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le ht h.le
  have hn : t + 2 * logSum m t⁻¹ < u + 2 * logSum m u⁻¹ := by
    linarith only [h,logSum_anti hx he m]
  have hb : 0 < u + 2 * logSum m u⁻¹ := by
    have := logSum_nonneg hx m
    positivity
  exact (div_lt_div_of_pos_right hn (sq_pos_of_pos (odd_pos (inv_pos.mpr ht).le m))).trans_le
    (div_le_div_of_nonneg_left hb.le (sq_pos_of_pos (odd_pos hx m))
      (pow_le_pow_left₀ (odd_pos hx m).le (odd_mono hx he m) 2))

theorem response_bounds (ht : 0 < t) (m : ℕ) :
    loss (2*m+1) t ≤ response m t ∧
      response m t ≤ (2*(m:ℝ)+1) * loss (2*m+1) t := by
  have hx := (inv_pos.mpr ht).le
  have hh : logSum m t⁻¹ ≤ (m:ℝ)*t := by
    have h := mul_le_mul_of_nonneg_right (degree_bound hx m) ht.le
    rw [mul_comm t⁻¹,mul_assoc,inv_mul_cancel₀ ht.ne',mul_one] at h
    exact h
  rw [loss_value ht,one_div,response,← mul_div_assoc]
  constructor
  · exact div_le_div_of_nonneg_right (by linarith only [logSum_nonneg hx m]) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (by linarith only [hh]) (sq_nonneg _)

theorem loss_deriv (ht : 0 < t) (m : ℕ) :
    HasDerivAt (loss (2*m+1)) (response m t / t) t := by
  have hx := inv_pos.mpr ht
  have ho := odd_pos hx.le m
  have hd := (odd_deriv hx m).comp t (hasDerivAt_inv ht.ne')
  have he : response m t / t =
      (1 * (odd t⁻¹ m)^2 - t * (↑(2:ℕ) * (odd t⁻¹ m)^(2-1:ℕ) *
        (odd t⁻¹ m * logSum m t⁻¹ * (-(t^2)⁻¹)))) / ((odd t⁻¹ m)^2)^2 := by
    unfold response
    norm_num
    field_simp
    <;> ring
  rw [he]
  apply ((hasDerivAt_id' t).fun_div (hd.fun_pow 2)
    (sq_pos_of_pos ho).ne').congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with y hy
  simpa only [one_div,Function.comp_apply] using loss_value (show 0 < y from hy) m

end Patterns.Weighted.AxisBand
