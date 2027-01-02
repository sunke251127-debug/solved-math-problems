import Patterns.AxisFlowWaveMass

/-!
# Bounds for a single score before integration

Each mode spends at most one of the free
geometric factors. The remaining power is the
binomial order of the actual row.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem wave_raw_bound (c : Center) (z : ℝ) (i : ℕ) (hx : 0 < x) (hu : x < 1)
    (hn : ‖X‖ = x) (hb : waveDecay x X*‖V‖ ≤
      L*waveCeiling (Density.root c.p z x) (boundary c) (i+rowShift c)) :
    ‖arcFree (i+degreeShift c) (offset c) X*V‖ ≤
      L*waveMass c z x i*waveDecay x X^(i+degreeShift c) := by
  have hw := (wave_decay hu hn).1
  rw [norm_mul,wave_free_mod _ _ hx hu hn,pow_succ,waveMass]
  linarith only [mul_le_mul_of_nonneg_left hb
    (show 0 ≤ ‖arcFree (i+degreeShift c) (offset c) x‖*
      waveDecay x X^(i+degreeShift c) by positivity)]

theorem SaddlePoint.raw_bound (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide)
    (m : WaveMode) (hi : i ≤ c.k+1) (hn : ‖X‖ = x) :
    ‖m.input (h.panel d) c z i X‖ ≤
      m.growth c.k*waveMass c z x i*waveDecay x X^(i+degreeShift c) := by
  have hx := h.center.1.1
  have hu := h.center.1.2
  have hv := (wave_budget (p:=c.p) c.hp hx hu h.weight hn).value_bound
    (boundary c) (i+rowShift c)
  obtain ⟨hw,hl⟩ := wave_decay hu hn
  cases m with
  | count =>
    simp only [WaveMode.input,wave_words,WaveMode.growth]
    apply wave_raw_bound c z i hx hu hn
    rw [one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans hv
  | move =>
    simp only [WaveMode.input]
    rw [h.move_wave,wave_words,WaveMode.growth,mul_left_comm]
    apply wave_raw_bound c z i hx hu hn
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul (h.move_bound hr d hn) hv (norm_nonneg _) (by positivity)
  | rate =>
    simp only [WaveMode.input]
    rw [h.rate_wave,WaveMode.growth]
    exact wave_raw_bound c z i hx hu hn (h.integrand_bound hr d hi hn)

end Patterns.Weighted.AxisFlow
