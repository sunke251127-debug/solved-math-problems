import Patterns.AxisFlowPulseCases

/-!
# The modulus difference of a complex root pair

An exact identity records how a mismatch between
the single and double tile phases decreases the
difference between the two root moduli.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R L M N Q : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped Real ComplexConjugate

theorem angle_sum (U V : ℂ) :
    ‖U+V‖^2=‖U‖^2+‖V‖^2+2*(U*conj V).re := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem angle_cross (U V : ℂ) :
    ((U+V)^2*conj (-(U*V))).re =
      -((‖U‖^2+‖V‖^2)*(U*conj V).re+2*‖U‖^2*‖V‖^2) := by
  rw [sq (U+V)]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,
    Complex.mul_im,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,
    Complex.neg_re,Complex.neg_im]
  ring

theorem angle_identity (hs : S=U+V) (hz : Z= -(U*V)) :
    (‖U‖+‖V‖)^2*(‖S‖^2-(‖U‖-‖V‖)^2) =
    2*(‖S‖^2*‖Z‖-(S^2*conj Z).re) := by
  rw [hs,hz,angle_cross,angle_sum,norm_neg,norm_mul]
  ring

theorem angle_majorize (hs : S=U+V) (hz : Z= -(U*V)) (hm : ‖S‖ ≤ M) :
    2*(M^2*‖Z‖-(S^2*conj Z).re) ≤
      (‖U‖+‖V‖)^2*(M^2-(‖U‖-‖V‖)^2) := by
  have hl : 0 ≤ (‖U‖+‖V‖)^2-2*‖Z‖ := by
    rw [hz,norm_neg,norm_mul]
    linarith only [sq_nonneg ‖U‖,sq_nonneg ‖V‖]
  have hh := mul_nonneg hl (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg S) hm 2))
  linarith only [hh,angle_identity hs hz]

end Patterns.Weighted.AxisFlow
