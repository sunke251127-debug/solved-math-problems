import Patterns.AxisFlowAngleModuli

/-!
# The loss in terms of the share

Replacing the fraction of shortest singles by 1 − x
removes the finite geometric sum. All the remaining
parameters are dimensionless.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R L M N Q : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped Real ComplexConjugate

def angleLoss (p : ℕ) (x e t : ℝ) := e*(1-e)/4*(1-x)^2*angleCost p t

theorem angle_scale (p : ℕ) (hx : 0 < x) (hz : 0 < z) :
    2*Density.gap p z x^2*Density.words p x*Density.root p z x*
      (Density.share p x z*(1-Density.share p x z)/4) =
        Density.words p x^2*(z*x^p) := by
  have hg : 0 < Density.gap p z x := Density.gap_pos hx hz
  calc
    _ = Density.words p x^2*((Density.gap p z x^2-Density.words p x^2)/4) := by
      have he : Density.share p x z = Density.words p x / Density.gap p z x := rfl
      rw [he,Density.root]
      field_simp <;> ring
    _ = _ := by rw [saddle_identity p hx hz]; ring

theorem angle_short (hp : 0 < p) (hx : 0 < x) (hu : x < 1) :
    Density.words p x*(1-x) ≤ x := by
  have hh : Density.words p x*(1-x)=x*(1-x^p) := by
    have hn := sub_pos.mpr hu
    unfold Density.words
    field_simp <;> ring
  rw [hh]
  linarith only [mul_nonneg hx.le (pow_nonneg hx.le p)]

theorem angle_pay (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (t : ℝ) :
    2*Density.gap p z x^2*Density.words p x*Density.root p z x*
      angleLoss p x (Density.share p x z) t ≤ x^2*(z*x^p)*angleCost p t := by
  have hm := Density.words_pos hp hx hu
  have hh := pow_le_pow_left₀ (mul_nonneg hm.le (sub_nonneg.mpr hu.le)) (angle_short hp hx hu) 2
  rw [mul_pow] at hh
  rw [angleLoss,← mul_assoc,← mul_assoc,angle_scale p hx hz]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
    (show 0 ≤ z*x^p by positivity)) (angle_nonneg p t)]

end Patterns.Weighted.AxisFlow
