import Patterns.AxisFlowAngleFirst

/-!
# The phase mismatch of one double tile and two shortest singles

The two alternatives have lengths p and 2. Their
angular separation is exactly (p − 2)t, including
the negative difference at width one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R L M N Q : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped Real ComplexConjugate

def angleCost (p : ℕ) (t : ℝ) := 1-Real.cos (((p:ℝ)-2)*t)

theorem angle_nonneg (p : ℕ) (t : ℝ) : 0 ≤ angleCost p t :=
  sub_nonneg.mpr (Real.cos_le_one _)

theorem angle_conj (v : ℝ) : conj (phaseUnit v) = phaseUnit (-v) := by
  simp [phaseUnit,← Complex.exp_conj]

theorem angle_phase (x z t : ℝ) (p : ℕ) :
    (arcPoint x t^2*conj ((z:ℂ)*arcPoint x t^p)).re =
      x^2*(z*x^p)*Real.cos (((p:ℝ)-2)*t) := by
  have he : arcPoint x t^2*conj ((z:ℂ)*arcPoint x t^p) =
      (↑(x^2*(z*x^p)):ℂ)*phaseUnit (-(((p:ℝ)-2)*t)) := by
    rw [phase_arc_power,phase_arc_power,map_mul,map_mul,Complex.conj_ofReal,
      Complex.conj_ofReal,angle_conj,show -(((p:ℝ)-2)*t) = (↑(2:ℕ):ℝ)*t+ -((p:ℝ)*t) by
        push_cast; ring,phase_join]
    push_cast
    ring
  rw [he,Complex.re_ofReal_mul,phaseUnit,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re,
    Real.cos_neg]

theorem angle_defect (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (t : ℝ) :
    x^2*(z*x^p)*angleCost p t ≤
      Density.words p x^2*‖(z:ℂ)*arcPoint x t^p‖-
        (arcStep p (arcPoint x t)^2*conj ((z:ℂ)*arcPoint x t^p)).re := by
  have hh := angle_remainder (angle_square hp hu (arc_norm hx.le t)) ((z:ℂ)*arcPoint x t^p)
  have he : ‖(z:ℂ)*arcPoint x t^p‖ = z*x^p := by
    rw [norm_mul,Complex.norm_of_nonneg hz.le,norm_pow,arc_norm hx.le]
  rw [angle_phase,he] at hh
  rw [he,angleCost]
  linarith only [hh]

end Patterns.Weighted.AxisFlow
