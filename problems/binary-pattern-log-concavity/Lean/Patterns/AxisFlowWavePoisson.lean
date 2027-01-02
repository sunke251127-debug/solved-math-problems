import Patterns.AxisFlowWaveDamping

/-!
# The integral of the squared attenuation

Two copies of the real attenuation supply the
natural width of the main arc. The normalization
comes from the constant coefficient of the geometric
series, evaluated on the same circle.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

open scoped Real

theorem wave_poisson (hx : 0 < x) (hu : x < 1) (hn : ‖X‖ = x) :
    waveDecay x X ^ 2 = (1-x)/(1+x)*(2*((1-X)⁻¹).re-1) := by
  have hd := (sub_pos.mpr hu).trans_le (wave_dist hn)
  have he : ‖1-X‖^2 = 1+x^2-2*X.re := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,
      Complex.normSq_eq_norm_sq,hn,one_mul,Complex.conj_re]
  rw [waveDecay,Complex.inv_re,Complex.sub_re,Complex.one_re,Complex.normSq_eq_norm_sq]
  field_simp
  linarith only [congrArg (fun y => (1-x)*y) he,he,congrArg (fun y => x*y) he]

theorem wave_unit_ne (hx : 0 < x) (hu : x < 1) (t : ℝ) : 1-arcPoint x t ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr hu).trans_le (wave_dist (arc_norm hx.le t)))

theorem wave_unit_cont (hx : 0 < x) (hu : x < 1) :
    Continuous (fun t => (1-arcPoint x t)⁻¹) := by
  apply Continuous.inv₀ _ (wave_unit_ne hx hu)
  unfold arcPoint
  fun_prop

theorem wave_unit_integral (hx : 0 < x) (hu : x < 1) :
    (∫ t in -π..π, (1-arcPoint x t)⁻¹) = (2:ℂ)*π := by
  have hi : (2:ℂ)*π ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have he := (arc_free 0 0).scan hx hu 0
  rw [arcScan,div_eq_iff hi] at he
  simpa [arcFree,arcPhase,shifted] using he

theorem wave_re_integral (hx : 0 < x) (hu : x < 1) :
    (∫ t in -π..π, ((1-arcPoint x t)⁻¹).re) = 2*π := by
  have hh : IntervalIntegrable (fun t => (1-arcPoint x t)⁻¹) volume (-π) π :=
    (wave_unit_cont hx hu).intervalIntegrable _ _
  have he := Complex.reCLM.intervalIntegral_comp_comm (μ:=volume) hh
  rw [wave_unit_integral hx hu] at he
  simpa using he

end Patterns.Weighted.AxisFlow
