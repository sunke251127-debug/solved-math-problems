import Patterns.AxisFlowOuterMass
import Patterns.AxisFlowTrackCut

/-!
# Integrating up to a variable angle

Use a single real integral on the positive
side of the circle. The cost is measured in
the same units as the central sign tests.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def SaddlePoint.prefixTrack (h : SaddlePoint c z x) (d : ArcSide)
    (m : WaveMode) (w : WavePart) (v : ℝ) :=
  (∫ u in (0:ℝ)..v, h.track d w m u)/π

theorem SaddlePoint.prefix_eq (h : SaddlePoint c z x) (hk : 2 ≤ c.k)
    (d : ArcSide) (m : WaveMode) (w : WavePart) (t : ℝ) :
    h.prefixTrack d m w (waveSD c z x*t) =
      coreFactor c z x*(waveSlice x t c.n (w.integrand m (h.panel d) c z)).re := by
  have he := track_stretch (h.angle_continuous hk d w m) h.sd_pos t
  change (∫ u in -(waveSD c z x*t)..(waveSD c z x*t), h.track d w m u) = _ at he
  rw [track_double (h.track_continuous hk d w m) (h.track_even hk d w m)] at he
  simp only [atAngle,intervalIntegral.integral_div,Complex.div_ofReal_re] at he
  rw [prefixTrack,coreFactor,waveSlice,show (2:ℂ)*π=↑(2*π) by push_cast <;> rfl,
    Complex.div_ofReal_re]
  have hb (y : ℝ) : y/π=(2*y)/(2*π) := by ring
  rw [hb,he]
  ring

theorem SaddlePoint.outer_read (h : SaddlePoint c z x) (hr : h.range)
    (ht : 0 ≤ t) (hu : t ≤ π) (hq : OuterSmall c.k (waveCut x t))
    (d : ArcSide) (m : WaveMode) (w : WavePart) :
    |w.read (h.full d m)-h.prefixTrack d m w (waveSD c z x*t)| ≤ 3/10^12 := by
  have hk := hr.2.1
  have hv := h.outer_omission hr ht hu hq d m w
  have hh : coreFactor c z x*‖waveOmission w m (h.panel d) c z t‖ ≤ 3/10^12 := by
    rw [coreFactor,div_mul_eq_mul_div,div_le_iff₀ (h.mass_pos _)]
    linarith only [hv]
  rw [h.full_read hr,h.prefix_eq (by omega : 2 ≤ c.k),
    ← mul_sub,← Complex.sub_re,abs_mul,abs_of_pos h.factor_pos]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) h.factor_pos.le).trans hh

end Patterns.Weighted.AxisFlow
