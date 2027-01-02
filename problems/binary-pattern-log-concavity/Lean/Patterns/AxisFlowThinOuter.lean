import Patterns.AxisFlowThinTrack

/-!
# From the full readings to ten standard deviations

Retain the unnormalized half integral so that
the remaining Gaussian comparison uses exactly
the same multiplicative scale on both coordinates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem thin_tail_integral (hv : 10 ≤ v) (hg : 0 ≤ g) (hy : 0 ≤ y)
    (hf : Continuous f)
    (ht : ∀ u, 10 ≤ u → u ≤ v → |f u| ≤ 0+5/10^14*thinBudget g y*(10/u)^42)
    (ha : |M-(∫ u in (0:ℝ)..v, f u)/π| ≤ 3/10^12) :
    |π*M-(∫ u in (0:ℝ)..10, f u)| ≤ 1/10^8*(1+g+y) := by
  have hh := track_major hv (by unfold thinBudget; positivity :
    0 ≤ 5/10^14*thinBudget g y) ht
  have hm : |π*M-(∫ u in (0:ℝ)..v, f u)| ≤ π*(3/10^12) := by
    rw [show π*M-(∫ u in (0:ℝ)..v, f u)=π*(M-(∫ u in (0:ℝ)..v, f u)/π) by
      rw [mul_sub,mul_div_cancel₀ _ Real.pi_pos.ne'],abs_mul,abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left ha Real.pi_pos.le
  apply (abs_sub_le _ (∫ u in (0:ℝ)..v, f u) _).trans
  apply (add_le_add hm le_rfl).trans
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 10) (hf.intervalIntegrable 10 v),add_sub_cancel_left]
  unfold thinBudget at hh
  linarith only [hh,Real.pi_lt_four,hg,hy]

theorem SaddlePoint.thin_limit (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) :
    10 ≤ waveSD c z x*thinAngle c.p := by
  have hh := mul_le_mul_of_nonneg_right (h.bell_threshold hr hk) (thin_angle hr.1).1.le
  rw [mul_assoc,thin_angle_eq (show 0 < c.p from c.hp)] at hh
  linarith only [hh]

end Patterns.Weighted.AxisFlow
