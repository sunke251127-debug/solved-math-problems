import Patterns.AxisFlowAngleIdentity

/-!
# The shortest ordinary tile controls the loss

Removing the first summand from the ordinary tile
polynomial bounds the cost of all other phases
solely in terms of the positive mass.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R L M N Q : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped Real ComplexConjugate

theorem angle_remove (hp : 0 < p) (hu : x < 1) (hn : ‖X‖ = x) :
    ‖arcStep p X-X‖ ≤ Density.words p x-x := by
  obtain _|p := p
  · omega
  rw [arcStep,← wave_steps_sum _ hu,sum_range_succ',sum_range_succ',pow_one,pow_one,
    add_sub_cancel_right,add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  simp only [norm_pow,hn,le_refl]

theorem angle_square (hp : 0 < p) (hu : x < 1) (hn : ‖X‖ = x) :
    ‖arcStep p X^2-X^2‖ ≤ Density.words p x^2-x^2 := by
  have h₁ := angle_remove hp hu hn
  have h₂ : ‖arcStep p X+X‖ ≤ Density.words p x+x :=
    (norm_add_le _ _).trans (add_le_add (wave_steps_norm _ hu hn) hn.le)
  rw [sq_sub_sq,sq_sub_sq,norm_mul]
  exact mul_le_mul h₂ h₁ (norm_nonneg _) ((norm_nonneg _).trans h₂)

theorem angle_remainder (h : ‖S^2-X^2‖ ≤ M^2-x^2) (Z : ℂ) :
    (S^2*conj Z).re-(X^2*conj Z).re ≤ (M^2-x^2)*‖Z‖ := by
  rw [← Complex.sub_re,← sub_mul]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

end Patterns.Weighted.AxisFlow
