import Patterns.AxisFlowPhaseDrift

/-!
# Transforming the original quadratic equation

The linear and constant terms of the centered
equation use the first and second powers of
one common factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R : ℝ}
  {X Y U V A B D W G Z : ℂ}

theorem phase_masses (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    Density.words p x=(1-waveRatio (Density.share p x z))*Density.root p z x ∧
    z*x^p=waveRatio (Density.share p x z)*Density.root p z x^2 := by
  have hs : Density.words p x = Density.root p z x+waveSmall p z x := by
    unfold Density.root waveSmall
    ring
  have ht : z*x^p= -(Density.root p z x*waveSmall p z x) := by
    unfold Density.root waveSmall
    linarith only [saddle_identity p hx hz]
  rw [wave_real_ratio hp hx hu hz] at hs ht
  constructor
  · rw [hs]
    ring
  rw [ht]
  ring

theorem phase_linear_eq (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (t : ℝ) :
    phaseLinear p x (Density.share p x z) t =
      arcStep p (arcPoint x t)*phaseScale p x z t := by
  have hs : (Density.words p x:ℂ) =
      (↑(1-waveRatio (Density.share p x z)):ℂ)*(Density.root p z x:ℂ) :=
    by exact_mod_cast (phase_masses hp hx hu hz).1
  have hw := Complex.ofReal_ne_zero.mpr (Density.words_pos hp hx hu).ne'
  have hr := Complex.ofReal_ne_zero.mpr (wave_root_pos hp hx hu hz).ne'
  rw [phaseLinear,phase_one_eq,phaseScale]
  field_simp
  rw [hs]
  ring

theorem phase_constant_eq (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (t : ℝ) :
    phaseConstant p x (Density.share p x z) t =
      (z:ℂ)*arcPoint x t^p*phaseScale p x z t^2 := by
  have ht : (z:ℂ)*(↑(x^p):ℂ) =
      (waveRatio (Density.share p x z):ℂ)*(Density.root p z x:ℂ)^2 :=
    by exact_mod_cast (phase_masses hp hx hu hz).2
  have hr := Complex.ofReal_ne_zero.mpr (wave_root_pos hp hx hu hz).ne'
  rw [phaseConstant,phase_two_eq,phaseScale,phase_arc_power,← mul_assoc (z:ℂ),ht]
  field_simp <;> ring

end Patterns.Weighted.AxisFlow
