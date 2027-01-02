import Patterns.AxisFlowThinEnvelope

/-!
# The companion is small relative to the Gaussian mass

On the central interval the coefficient costs at
most a factor of 1.001 above the common height.
The power ratio carries through unchanged.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

variable {h : SaddlePoint c z x}

theorem BellWindow.thin_small (b : BellWindow h t A B)
    (hn : 400000*(c.p:ℝ) ≤ waveSD c z x) :
    (c.p:ℝ)*t ≤ waveSD c z x*t/400000 := by
  linarith only [mul_le_mul_of_nonneg_right hn b.pos]

theorem BellWindow.thin_leading (b : BellWindow h t A B)
    (hn : 400000*(c.p:ℝ) ≤ waveSD c z x) :
    ‖A‖^(slotsAt c-1) ≤ bellModel (waveSD c z x*t)+bellMajor (waveSD c z x*t)/400000 := by
  have hh := (norm_sub_norm_le (A^(slotsAt c-1)) (bellModel (waveSD c z x*t):ℂ)).trans b.power
  rw [norm_pow,Complex.norm_of_nonneg (bell_weight _).1.le] at hh
  linarith only [hh,thin_envelope b.coord b.band (b.thin_small hn)]

theorem BellWindow.companion (b : BellWindow h t A B)
    (hn : 400000*(c.p:ℝ) ≤ waveSD c z x) :
    ‖bellLead c z x t B A‖ ≤
      thinPower (slotsAt c) (Density.share c.p x z)*thinAmp (Density.share c.p x z)
        (waveSD c z x*t) := by
  have ht : 1+2*((c.p:ℝ)*t) ≤ 1001/1000 := by
    linarith only [b.thin_small hn,b.center]
  have he := (Density.share_bounds (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight).1
  have hp := thin_pos (slotsAt c) he
  have hv : 0 ≤ bellHeight (Density.share c.p x z) := by linarith only [h.height_range.1]
  have hb := b.band
  apply b.thin.lead.2.trans
  rw [mul_assoc,thinAmp]
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply (mul_le_mul (b.thin_leading hn) (mul_le_mul_of_nonneg_left ht hv)
    (by positivity) ((by positivity : 0 ≤ ‖A‖^(slotsAt c-1)).trans (b.thin_leading hn))).trans
  exact le_of_eq (by ring)

end Patterns.Weighted.AxisFlow
