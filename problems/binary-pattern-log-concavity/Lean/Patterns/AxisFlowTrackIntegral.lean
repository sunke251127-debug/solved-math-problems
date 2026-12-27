import Patterns.AxisFlowTrackValue

/-!
# One real integral on the positive half of the arc

The factor from changing variables cancels the
standard deviation in the normalization. Reflection
then replaces the integral by twice its positive half.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real ComplexConjugate

theorem track_stretch (hf : Continuous F) (hx : 0 < x) (t : ℝ) :
    (∫ u in -(x*t)..(x*t), (F (u/x)).re) = x*(∫ v in -t..t, F v).re := by
  have hr := Complex.reCLM.intervalIntegral_comp_comm
    (μ:=volume) (hf.intervalIntegrable (-t) t)
  simp only [Complex.reCLM_apply] at hr
  rw [intervalIntegral.integral_comp_div (fun v => (F v).re) hx.ne',
    neg_div,mul_div_cancel_left₀ _ hx.ne',smul_eq_mul,hr]

theorem track_double (hf : Continuous f) (he : ∀ t, f (-t) = f t) (t : ℝ) :
    (∫ v in -t..t, f v) = 2*∫ v in (0:ℝ)..t, f v := by
  have hh := intervalIntegral.integral_comp_neg (a:=0) (b:=t) f
  simp only [he,neg_zero] at hh
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (μ:=volume) (hf.intervalIntegrable (-t) 0) (hf.intervalIntegrable 0 t),← hh,two_mul]

theorem SaddlePoint.slice_track (h : SaddlePoint c z x) (hk : 2 ≤ c.k)
    (d : ArcSide) (m : WaveMode) (w : WavePart) :
    h.slice d m w = (∫ u in (0:ℝ)..trackEnd c z x, h.track d w m u)/π := by
  have he := track_stretch (h.angle_continuous hk d w m) h.sd_pos (waveSpan x)
  change (∫ u in -trackEnd c z x..trackEnd c z x, h.track d w m u) = _ at he
  rw [track_double (h.track_continuous hk d w m) (h.track_even hk d w m)] at he
  simp only [atAngle,intervalIntegral.integral_div,Complex.div_ofReal_re] at he
  rw [slice,coreFactor,waveSlice,show (2:ℂ)*π=↑(2*π) by push_cast <;> rfl,
    Complex.div_ofReal_re]
  have hb (y : ℝ) : y/π=(2*y)/(2*π) := by ring
  rw [hb,he]
  ring

end Patterns.Weighted.AxisFlow
