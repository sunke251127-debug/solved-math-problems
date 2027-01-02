import Patterns.AxisFlowWaveCenter
import Patterns.AxisFlowArcShift

/-!
# The free geometric factor along the circle

Its modulus is a real attenuation between zero
and one. One copy controls the displacement by
a single letter in either direction.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

def waveDecay (x : ℝ) (X : ℂ) := (1-x)/‖1-X‖

theorem wave_dist (hn : ‖X‖ = x) : 1-x ≤ ‖1-X‖ := by
  simpa only [norm_one,hn] using norm_sub_norm_le (1:ℂ) X

theorem wave_decay (hu : x < 1) (hn : ‖X‖ = x) :
    0 < waveDecay x X ∧ waveDecay x X ≤ 1 := by
  have hd := (sub_pos.mpr hu).trans_le (wave_dist hn)
  exact ⟨div_pos (sub_pos.mpr hu) hd,(div_le_one hd).mpr (wave_dist hn)⟩

theorem wave_free_mod (s a : ℕ) (hx : 0 < x) (hu : x < 1) (hn : ‖X‖ = x) :
    ‖arcFree s a X‖ = ‖arcFree s a x‖*waveDecay x X^(s+1) := by
  have hd := (sub_pos.mpr hu).trans_le (wave_dist hn)
  have hl := sub_pos.mpr hu
  have he : ‖(1:ℂ)-x‖ = 1-x := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_of_nonneg hl.le]
  simp only [arcFree,waveDecay,norm_mul,norm_div,norm_pow,norm_one,hn,he,
    Complex.norm_of_nonneg hx.le,div_pow]
  field_simp <;> ring

theorem wave_phase_norm (d : ArcSide) (hx : 0 < x) (hn : ‖X‖ = x) :
    ‖d.phase x X-1‖ = ‖X-(x:ℂ)‖/x := by
  cases d with
  | before =>
    rw [ArcSide.phase,div_sub_one (Complex.ofReal_ne_zero.mpr hx.ne'),
      norm_div,Complex.norm_of_nonneg hx.le]
  | after =>
    have ht : X ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hx)
    rw [ArcSide.phase,div_sub_one ht,norm_div,hn,norm_sub_rev]

theorem wave_phase_dist (hu : x < 1) (hn : ‖X‖ = x) :
    ‖X-(x:ℂ)‖ ≤ 2*‖1-X‖ := by
  have he : ‖(1:ℂ)-x‖ = 1-x := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_of_nonneg (sub_pos.mpr hu).le]
  have ht := norm_sub_le ((1:ℂ)-x) (1-X)
  rw [show (1:ℂ)-x-(1-X) = X-x by ring,he] at ht
  linarith only [ht,wave_dist hn]

theorem wave_phase_bound (d : ArcSide) (hx : 0 < x) (hu : x < 1) (hn : ‖X‖ = x) :
    waveDecay x X*‖d.phase x X-1‖*Density.geom x ≤ 2 := by
  have hd := (sub_pos.mpr hu).trans_le (wave_dist hn)
  have hl := sub_pos.mpr hu
  rw [wave_phase_norm d hx hn,waveDecay,Density.geom]
  field_simp
  linarith only [wave_phase_dist hu hn]

end Patterns.Weighted.AxisFlow
