import Patterns.AxisFlowWaveMix

/-!
# A common envelope on the full circle

The bound is uniform in the angle and the actual
width. It applies to every coordinate including
the two signed slopes, with no division by a
root difference or passage to a limiting score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

def waveEnvelope (m : WaveMode) (c : Center) (z x : ℝ) :=
  2*((slotsAt c:ℝ)+1)*(m.growth c.k*waveMass c z x c.k)

theorem SaddlePoint.envelope_pos (h : SaddlePoint c z x) (m : WaveMode) :
    0 < waveEnvelope m c z x := by
  unfold waveEnvelope
  exact mul_pos (by positivity) (mul_pos (m.growth_pos _) (h.mass_pos _))

theorem SaddlePoint.envelope (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide)
    (w : WavePart) (m : WaveMode) (hn : ‖X‖ = x) :
    ‖w.integrand m (h.panel d) c z X‖ ≤
      waveEnvelope m c z x*waveDecay x X^(c.k-1) := by
  have hx := h.center.1.1
  have hu := h.center.1.2
  have ha : 0 < Density.base c.p z x := (h.panel d).scale_pos
  have hm := h.near_bound hr d m (i:=c.k) (by omega) (by omega) hn
  have hl := h.near_bound hr d m (i:=c.k-1) le_rfl (by omega) hn
  have hv := h.near_bound hr d m (i:=c.k+1) (by omega) le_rfl hn
  have ht := wave_mass_next c z hx hu (c.k-1)
  rw [Nat.sub_add_cancel c.hk] at ht
  rw [wave_mass_next c z hx hu c.k] at hv
  rw [waveEnvelope,← saddle_scale_sq c,mul_assoc (2*_),
    WavePart.integrand,WavePart.combine]
  refine w.blend_bound (saddle_scale_pos c).le ?_ hm ?_
  · rw [norm_mul,Complex.norm_of_nonneg (h.panel d).scale_pos.le,ht]
    change Density.base c.p z x*_ ≤ _
    linarith only [mul_le_mul_of_nonneg_left hl ha.le]
  rw [norm_div,Complex.norm_of_nonneg (h.panel d).scale_pos.le,div_le_iff₀ (h.panel d).scale_pos]
  change _ ≤ _*Density.base c.p z x
  linarith only [hv]

end Patterns.Weighted.AxisFlow
