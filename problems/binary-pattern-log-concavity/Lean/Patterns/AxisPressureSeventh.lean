import Patterns.AxisPressureElasticity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The small drop forces a large normalized score

Use a tangent to the exponential at the upper endpoint.
Already the crude bound e < 3 suffices. There is no score
cutoff assumption in this argument.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Real Switch AxisBand Density.Barrier

variable {P j : ℕ} {z t : ℝ}

theorem exp_segment {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ 7) :
    exp u ≤ 313*u := by
  have h : 7 ≤ u * exp (7-u) := by
    have hm := mul_le_mul_of_nonneg_left (add_one_le_exp (7-u)) (zero_le_one.trans hl)
    nlinarith only [hm,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have h' := mul_le_mul_of_nonneg_right h (exp_pos u).le
  rw [mul_assoc,← exp_add,sub_add_cancel] at h'
  have hh := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 7
  rw [← exp_nat_mul] at hh
  norm_num at hh
  linarith only [h',mul_le_mul_of_nonneg_left hh (zero_le_one.trans hl),hl]

theorem loss_large (ht : 2000 ≤ t) (ho : j%2=1)
    (hu : ((j:ℝ)+1)/√t ≤ 7) : 1/2 ≤ ((j:ℝ)+1) * loss j t := by
  have ht' : 0 < t := by linarith
  have hr : 44 ≤ √t := (Real.le_sqrt (by norm_num) ht'.le).mpr (by linarith)
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have he : exp (((j:ℝ)+1)/√t) ≤ 8*((j:ℝ)+1) := by
    rcases le_total (((j:ℝ)+1)/√t) 1 with h|h
    · exact (exp_le_exp.mpr h).trans (by linarith [exp_one_lt_three])
    apply (exp_segment h hu).trans
    rw [← mul_div_assoc,div_le_iff₀ (Real.sqrt_pos.mpr ht')]
    nlinarith only [hr,hj,mul_nonneg hj (sub_nonneg.mpr hr)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (odd_loss ht' ho) (by positivity))
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith only [he]

theorem large_score (hp : 1 ≤ P) (hz : 2000 ≤ z/(P:ℝ)^2) (ho : j%2=1)
    (hd : drop P j z ≤ 1/4) : 7 < ((j:ℝ)+1)/√(z/(P:ℝ)^2) := by
  by_contra! h
  have hz' : 0 < z := by
    rw [le_div_iff₀ (by positivity)] at hz
    exact lt_of_lt_of_le (by positivity) hz
  have hl := loss_large hz ho h
  have hs : 2/3 ≤ scale 1 j := by
    unfold scale
    have hj : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    field_simp
    linarith
  have he := (drop_bounds hp hz' ho).1.trans hd
  unfold oddBranch Low.oddGap at he
  linarith only [he,mul_le_mul hs hl (by norm_num) (by unfold scale; positivity)]

end Patterns.Weighted.AxisPressure
