import Patterns.AxisFlowWaveEnvelope
import Patterns.AxisFlowWaveContinuous
import Patterns.AxisFlowWaveResidual

/-!
# A certified bound for each of the nine omitted integrals

The bound is on the integral before division by
the central count. It retains the true geometric
width and the endpoint of the chosen arc.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

open scoped Real

def waveOmission (w : WavePart) (m : WaveMode) (a : ArcPanel) (c : Center) (z u : ℝ) :=
  arcScan a.radius c.n (w.integrand m a c z) - waveSlice a.radius u c.n (w.integrand m a c z)

theorem SaddlePoint.tail (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide)
    (w : WavePart) (m : WaveMode) (hv : 0 ≤ u) (hp : u ≤ π) :
    ‖waveOmission w m (h.panel d) c z u‖ ≤
      waveEnvelope m c z x*waveCut x u^(c.k-3)*((1-x)/(1+x)) := by
  have hk := hr.2.1
  exact wave_tail h.center.1.1 h.center.1.2 hv hp (h.envelope_pos m).le c.n
    (by omega : 3 ≤ c.k) (w.continuous m (h.panel d) (by omega : 2 ≤ c.k) z)
    (fun _ hx => h.envelope hr d w m hx)

theorem WaveMode.growth_le (m : WaveMode) (k : ℕ) :
    m.growth k ≤ 38*((k:ℝ)+3)^2 := by
  have hk := Nat.cast_nonneg (α:=ℝ) k
  cases m <;> simp only [growth] <;> linarith only [hk,sq_nonneg (k:ℝ)]

theorem SaddlePoint.envelope_le (h : SaddlePoint c z x) (m : WaveMode) :
    waveEnvelope m c z x ≤ 76*((c.k:ℝ)+3)^3*waveMass c z x c.k := by
  obtain ⟨_,hs,ht⟩ := slot_range c
  have hr : (slotsAt c:ℝ)+1 ≤ (c.k:ℝ)+3 := by exact_mod_cast (by omega : slotsAt c+1 ≤ c.k+3)
  have ha := mul_le_mul hr (m.growth_le c.k) (m.growth_pos _).le (by positivity)
  unfold waveEnvelope
  linarith only [mul_le_mul_of_nonneg_right ha (h.mass_pos c.k).le]

end Patterns.Weighted.AxisFlow
