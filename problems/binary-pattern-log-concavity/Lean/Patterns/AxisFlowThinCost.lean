import Patterns.AxisFlowThinMass

/-!
# Cost of each signed Gaussian replacement

A central error, the endpoint of the truncated
Gaussian and both outer integrals are included.
The power ratio is kept as a free variable.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem thin_integral_diff (he : 1/2 ≤ bellHeight e) (hg : 0 ≤ g) (hy : 0 ≤ y)
    (hf : Continuous f) (hh : ∀ u, 0 ≤ u → u ≤ 10 →
      |f u-bellTarget q g e u| ≤ thinError g y e u) :
    |(∫ u in (0:ℝ)..10, f u)-(∫ u in (0:ℝ)..10, bellTarget q g e u)| ≤
      (1+g)/400000*741+y*(1004/1000*thinMass e) := by
  have hd : Continuous (thinError g y e) :=
    (continuous_const.mul bell_major_continuous).add (continuous_const.mul (thin_amp_continuous e))
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable 0 10)
    ((bell_target_continuous q g e).intervalIntegrable 0 10),← Real.norm_eq_abs]
  apply le_trans _ (thin_error_integral he hg hy)
  apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num) _ (hd.intervalIntegrable 0 10)
  apply Eventually.of_forall
  intro u hu
  rw [Real.norm_eq_abs]
  exact hh u hu.1.le hu.2

theorem thin_endpoint (he : 1/2 ≤ bellHeight e) (hf : bellHeight e ≤ 1) (hg : 0 ≤ g)
    (q : ℝ) :
    |(∫ u in (0:ℝ)..10, bellTarget q g e u)-thinMass e*(g-q)| ≤ g/100000 := by
  have hp := (by linarith only [he] : 0 ≤ bellHeight e)
  have ht := (bell_weight 10).1
  rw [bell_target_integral,thinMass,mul_right_comm (bellHeight e) (g-q),
    sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left ht.le hf).trans bell_model_end) hg]

end Patterns.Weighted.AxisFlow
