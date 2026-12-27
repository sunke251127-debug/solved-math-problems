import Patterns.AxisFlowWaveRaw
import Patterns.AxisFlowWaveResult

/-!
# Majorizing the scaled score differences

All three adjacent rows retain a common power
of the attenuation. Use positivity of the
normalization to move the remaining factors.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem WavePart.blend_bound (w : WavePart) (ht : 0 ≤ t)
    (hl : ‖U‖ ≤ L) (hm : ‖M‖ ≤ L) (hr : ‖V‖ ≤ L) :
    ‖w.blend t U M V‖ ≤ 2*(t^2+1)*L := by
  have hp := (norm_nonneg M).trans hm
  cases w with
  | mid =>
    rw [blend]
    linarith only [hp,hm,mul_nonneg (sq_nonneg t) hp]
  | curv =>
    have hh : ‖(U+V)/2‖ ≤ L := by
      rw [norm_div,Complex.norm_two]
      linarith only [norm_add_le U V,hl,hr]
    rw [blend,norm_mul,norm_pow,Complex.norm_of_nonneg ht]
    have he : ‖M-(U+V)/2‖ ≤ 2*L := by linarith only [norm_sub_le M ((U+V)/2),hm,hh]
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg t),hp]
  | skew =>
    rw [blend,norm_div,Complex.norm_two,norm_mul,Complex.norm_of_nonneg ht]
    have he : ‖V-U‖ ≤ 2*L := by linarith only [norm_sub_le V U,hl,hr]
    have hh : t ≤ 2*(t^2+1) := by linarith only [sq_nonneg (t-1),sq_nonneg t]
    linarith only [mul_le_mul_of_nonneg_left he ht,mul_le_mul_of_nonneg_right hh hp]

theorem SaddlePoint.near_bound (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide)
    (m : WaveMode) (hl : c.k-1 ≤ i) (hi : i ≤ c.k+1) (hn : ‖X‖ = x) :
    ‖m.input (h.panel d) c z i X‖ ≤
      m.growth c.k*waveMass c z x i*waveDecay x X^(c.k-1) := by
  apply (h.raw_bound hr d m hi hn).trans
  obtain ⟨hw,hu⟩ := wave_decay h.center.1.2 hn
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw.le hu (by omega))
    (mul_nonneg (m.growth_pos _).le (h.mass_pos i).le)

end Patterns.Weighted.AxisFlow
