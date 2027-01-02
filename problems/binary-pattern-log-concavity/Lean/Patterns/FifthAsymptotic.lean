import Patterns.FifthSpacing
import Patterns.FifthError

/-!
# Inverting the length expansion

Here i indexes words of length n = i+24. The normalized errors of
X and of the switches have limits. In particular replacing z_n by
t + c/(n−12−d) has an error of order at most n⁻³.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Filter Set Topology Asymptotics

variable {t : ℝ}

private theorem large (d : ℝ) :
    Tendsto (fun i : ℕ => (i:ℝ)+12-d) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b+d))]
    with i hi
  linarith

private theorem ratio (d : ℝ) :
    Tendsto (fun i : ℕ => ((i:ℝ)+24)/((i:ℝ)+12-d)) atTop (𝓝 1) := by
  have h : Tendsto (fun i : ℕ => (12+d)/((i:ℝ)+12-d)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (large d)
  have h' := h.const_add 1
  rw [add_zero] at h'
  apply h'.congr'
  filter_upwards [(large d).eventually (eventually_gt_atTop 0)] with i hi
  have h₀ : 0 < (i:ℝ)+12-d := hi
  field_simp
  ring

theorem switch_cubic (ht : 0 < t) (he : septic t = 0) :
    Tendsto (fun i : ℕ => ((i:ℝ)+24)^3 *
      (switch i - t - speed t/((i:ℝ)+12-offset t))) atTop
      (𝓝 (linear t * speed t ^ 2)) := by
  have hx := (X_linear ht he).comp (switch_right ht he)
  have hs := shifted_speed ht he 24
  have h := (hx.mul (hs.pow 2)).mul (ratio (offset t))
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [(large (offset t)).eventually (eventually_gt_atTop 0)] with i hi
  have hd : 0 < (i:ℝ)+12-offset t := hi
  have hu := sub_pos.mpr (switch_gt ht he i)
  simp only [Function.comp_apply,X_at_switch ht he,Nat.cast_add,Nat.cast_ofNat]
  field_simp
  ring

theorem switch_error (ht : 0 < t) (he : septic t = 0) :
    (fun i : ℕ => switch i - t - speed t/((i:ℝ)+12-offset t))
      =O[atTop] (fun i : ℕ => 1/((i:ℝ)+24)^3) := by
  refine isBigO_of_div_tendsto_nhds ?_ (linear t * speed t ^ 2) ?_
  · filter_upwards with i
    exact fun h => (ne_of_gt (show (0:ℝ) < 1/((i:ℝ)+24)^3 by positivity) h).elim
  apply (switch_cubic ht he).congr'
  filter_upwards with i
  simp only [Pi.div_apply,div_div_eq_mul_div,div_one,mul_comm]

end Patterns.Weighted.Fifth.Steps
