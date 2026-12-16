import Patterns.RunGain

/-! The first correction also gives the optimal coefficient of 1/N for
each fixed column, by squeezing the two consecutive ratios. -/

noncomputable section
open Filter Topology
namespace Patterns.Weighted.RunProcess

variable (w : RunProcess)

private theorem inv_lim : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem quotient_limit (j s : ℕ) (hj : j ≤ s+1) :
    Tendsto (fun n : ℕ => w.quotient (n:ℝ)⁻¹ j s) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => 1-w.drift j s*(n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (inv_lim.const_mul (w.drift j s))
  have ha := ht.sub (((inv_lim.pow 2).const_mul ((s:ℝ)*(s+1)*w.p^2)).div_const 8)
  have hb := ht.add ((inv_lim.pow 2).const_mul
    ((s:ℝ)*(s+1)*(7*(w.p:ℝ)^2/8+w.p*(w.p+1))))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div, sub_zero, add_zero] at ha hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb
  · filter_upwards [eventually_ge_atTop (2*w.p*(s+1)*(s+2))] with n hn
    exact (w.long_zone n j s hj hn).prev.ratios.1
  · filter_upwards [eventually_ge_atTop (2*w.p*(s+1)*(s+2))] with n hn
    exact (w.long_zone n j s hj hn).prev.ratios.2

theorem diff_limit (j s : ℕ) (hj : j ≤ s+1) :
    Tendsto (fun n : ℕ => (n:ℝ) * (w.quotient (n:ℝ)⁻¹ j s -
      w.quotient (n:ℝ)⁻¹ (j+1) (s+1))) atTop (𝓝 (w.first j s)) := by
  have hl := (tendsto_const_nhds (x := w.first j s)).sub (inv_lim.const_mul (w.budget s))
  have hu := (tendsto_const_nhds (x := w.first j s)).add (inv_lim.const_mul (w.budget s))
  simp only [mul_zero, sub_zero, add_zero] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop (2*w.p*(s+1)*(s+2)), eventually_ge_atTop 1] with n hn h
    have hp : 0 < (n:ℝ) := by exact_mod_cast h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (w.long_zone n j s hj hn).difference.1 hp.le)
    apply le_of_eq
    field_simp
  · filter_upwards [eventually_ge_atTop (2*w.p*(s+1)*(s+2)), eventually_ge_atTop 1] with n hn h
    have hp : 0 < (n:ℝ) := by exact_mod_cast h
    refine le_trans (mul_le_mul_of_nonneg_left (w.long_zone n j s hj hn).difference.2 hp.le) ?_
    apply le_of_eq
    field_simp

theorem relative_limit (j s : ℕ) (hj : j ≤ s+1) :
    Tendsto (fun n : ℕ => (n:ℝ) * w.relative (n:ℝ)⁻¹ j s) atTop (𝓝 (w.first j s)) := by
  have hh := (w.diff_limit j s hj).div (w.quotient_limit j s hj) one_ne_zero
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2*w.p*(s+1)*(s+2))] with n hn
  have c := w.long_zone n j s hj hn
  have hq : 0 < w.quotient (n:ℝ)⁻¹ j s :=
    div_pos (by linarith [c.lower]) (by linarith [c.prev.lower])
  unfold relative
  change (n:ℝ) * (_-_) / _ = _
  rw [mul_div_assoc, sub_div, div_self hq.ne']

end Patterns.Weighted.RunProcess
