import Patterns.AxisFlowWaveMode

/-!
# Contribution of each root to the three waves

The root pair may be chosen separately at each
point. In particular the formulas require no
global analytic square root on the circle.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem SaddlePoint.split_wave (h : SaddlePoint c z x) (d : ArcSide) (i : ℕ)
    (hs : arcStep c.p X = A+B) (hz : (z:ℂ)*X^c.p = -(A*B)) (hn : A ≠ B)
    (m : WaveMode) :
    (A-B)*m.input (h.panel d) c z i X =
      m.term d c z x X (A-B) A i - m.term d c z x X (B-A) B i := by
  cases m with
  | count =>
    change (A-B)*arcWords c i z X = _
    rw [wave_words,mul_left_comm,wave_value_split hs hz]
    simp only [WaveMode.term,waveTerm,wavePower,WaveMode.level,WaveMode.step]
    ring
  | move =>
    change (A-B)*(h.panel d).diffWave c z i X = _
    rw [h.move_wave,wave_words,mul_left_comm (A-B),mul_left_comm (A-B),
      wave_value_split hs hz]
    simp only [WaveMode.term,waveTerm,wavePower,WaveMode.level,WaveMode.step]
    ring
  | rate =>
    change (A-B)*(h.panel d).rateWave c z i X = _
    rw [h.rate_wave,waveIntegrand,mul_left_comm,wave_body_pair hs hz hn,
      wave_coef_eq,wave_coef_eq]
    simp only [WaveMode.term,waveTerm,wavePower,WaveMode.level,WaveMode.step,waveCoefAt]
    ring

theorem wave_free_next (s a : ℕ) (X : ℂ) :
    arcFree (s+1) a X = arcFree s a X*waveG X := by
  unfold arcFree waveG
  rw [← Nat.add_assoc a s 1,pow_succ X (a+s),pow_succ (1-X) (s+1)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem wave_power_next (c : Center) (i : ℕ) (X A : ℂ) :
    wavePower c (i+1) X A = wavePower c i X A*(waveG X*A) := by
  unfold wavePower
  rw [show i+1+degreeShift c = i+degreeShift c+1 by omega,
    show i+1+rowShift c = i+rowShift c+1 by omega,wave_free_next,pow_succ]
  ring

end Patterns.Weighted.AxisFlow
