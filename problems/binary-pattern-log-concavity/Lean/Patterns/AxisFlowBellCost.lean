import Patterns.AxisFlowBellIntegral

/-!
# The total cost of replacing the count by its model

The pointwise error is integrated before using
any bound on the pressure profile. It gives a
linear inequality in that profile.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_difference (hf : Continuous f) {F : ℝ → ℝ} (hF : Continuous F)
    (hx : 0 ≤ x) (hh : ∀ u, 0 ≤ u → u ≤ 10 →
      |f u-F u| ≤ x/400000*bellMajor u+3/10^16) :
    (∫ u in (0:ℝ)..10, F u) ≤ (∫ u in (0:ℝ)..10, f u)+x/400000*741+3/10^15 := by
  have hi := (bell_major_continuous.intervalIntegrable (μ:=volume) 0 10).const_mul (x/400000)
  have hj : IntervalIntegrable (fun _ => (3:ℝ)/10^16) volume 0 10 := intervalIntegrable_const
  have hg := hF.intervalIntegrable (μ:=volume) 0 10
  have ht := hf.intervalIntegrable (μ:=volume) 0 10
  have he : (∫ u in (0:ℝ)..10, F u-f u) ≤
      ∫ u in (0:ℝ)..10, x/400000*bellMajor u+3/10^16 := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hg.sub ht) (hi.add hj)
    intro u hu
    linarith only [(abs_le.mp (hh u hu.1 hu.2)).1]
  rw [intervalIntegral.integral_sub hg ht,intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at he
  linarith only [he,mul_le_mul_of_nonneg_left bell_major_bound hx]

theorem SaddlePoint.focus_continuous (h : SaddlePoint c z x) (hk : 2 ≤ c.k)
    (d : ArcSide) (q : ℝ) : Continuous (h.focus d q) :=
  (continuous_const.mul (h.track_continuous hk d .curv .count)).sub
    (continuous_const.mul (h.track_continuous hk d .mid .count))

end Patterns.Weighted.AxisFlow
