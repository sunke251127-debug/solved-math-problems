import Patterns.AxisFlowRadialCoordinates

/-!
# Speed, variance and profile in the same coordinates

In this normalization the ratio of squared speed to
variance stays unchanged, with no bound needed on p.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k r : ℕ} {c : Center} {x z a b q d e m v f s g w y u t : ℝ}

theorem radial_speed (hp : 0 < p) (x e : ℝ) :
    Density.slope p x e = (p:ℝ)*radialSpeed (width p x) (radialLoss p x) e := by
  rw [saddle_speed,radialSpeed,radialLoss,width]
  field_simp <;> ring

theorem radial_var (hp : 0 < p) (x e : ℝ) :
    Density.spread p x e = (p:ℝ)^2*
      radialVar (width p x) (1/(p:ℝ)) (Density.geom (x^p)) (radialLoss p x) e := by
  rw [saddle_spread,radial_fixed hp,radialVar,radialMix,radialLoss]
  field_simp <;> ring

theorem radial_profile (hp : 0 < p) (x z : ℝ) :
    Density.profile p x z =
      radialSpeed (width p x) (radialLoss p x) (Density.share p x z)^2 /
      radialVar (width p x) (1/(p:ℝ)) (Density.geom (x^p)) (radialLoss p x) (Density.share p x z) := by
  rw [Density.profile,radial_speed hp,mul_pow,radial_var hp,mul_div_mul_left _ _ (by positivity)]

theorem radial_test (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (h : Density.profile p x z < w) :
    radialSpeed (width p x) (radialLoss p x) (Density.share p x z)^2 <
      w*radialVar (width p x) (1/(p:ℝ)) (Density.geom (x^p)) (radialLoss p x) (Density.share p x z) := by
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hu hz
  rw [Density.profile,div_lt_iff₀ (Density.spread_pos hp hx hu he hf),
    radial_speed hp,mul_pow,radial_var hp,mul_left_comm w] at h
  exact lt_of_mul_lt_mul_left h (by positivity)

end Patterns.Weighted.AxisFlow
