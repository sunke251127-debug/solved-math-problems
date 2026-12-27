import Patterns.AxisFlowCoreValues

/-!
# A common absolute error without estimating the denominator

The exact nine entries lie in a rectangular box
around the nine retained integrals. The radius
is absolute after multiplying by the common
physical scale.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g L : ℝ} {X : ℂ} {f F : ArcTriple}

theorem SaddlePoint.full_read (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide)
    (m : WaveMode) (w : WavePart) :
    w.read (h.full d m) =
      coreFactor c z x*(arcScan x c.n (w.integrand m (h.panel d) c z)).re := by
  have hb := h.count_pos hr
  have hx := h.center.1.1
  rw [full,ArcTriple.times_read,WavePart.integral,ArcPanel.extract,
    show (h.panel d).radius = x from rfl,
    arc_count c c.k hx h.center.1.2 h.weight.le,← Complex.ofReal_pow,← Complex.ofReal_mul,
    Complex.div_ofReal_re,coreMass]
  field_simp

theorem SaddlePoint.core_error (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide)
    (m : WaveMode) (w : WavePart) :
    |w.read (h.full d m)-h.slice d m w| ≤ 3/10^12 := by
  have ht := h.truncate hr d w m
  have hh : coreFactor c z x*‖waveOmission w m (h.panel d) c z (waveSpan x)‖ ≤ 3/10^12 := by
    rw [coreFactor,div_mul_eq_mul_div,div_le_iff₀ (h.mass_pos _)]
    linarith only [ht]
  rw [h.full_read hr,slice,← mul_sub,← Complex.sub_re,abs_mul,abs_of_pos h.factor_pos]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) h.factor_pos.le).trans hh

end Patterns.Weighted.AxisFlow
