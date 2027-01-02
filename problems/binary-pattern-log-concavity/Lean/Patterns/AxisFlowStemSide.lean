import Patterns.AxisFlowStemSplit

/-!
# Tracking imaginary parts without division

The signed imaginary part of A times the conjugate of B
keeps track of consecutive path values. Multiplication by
the imaginary part of the variable handles both half planes.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}
variable {w A B : ℂ}

namespace Stem

def side (w a b : ℂ) := w.im*(a.im*b.re-a.re*b.im)

theorem side_start (hw : w.im ≠ 0) (hx : 0 ≤ x) :
    0 ≤ side w (1+x*(1+w)) 1 ∧ 0 < side w ((1+w)*1) (1+x*(1+w)) := by
  simp only [side,Complex.add_im,Complex.add_re,Complex.one_im,Complex.one_re,
    Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re]
  constructor
  · linarith only [mul_nonneg hx (sq_nonneg w.im)]
  linarith only [sq_pos_of_ne_zero hw]

theorem side_steps (hw : w.im ≠ 0) (hz : 0 ≤ z)
    (ha : 0 ≤ side w A B) (hb : 0 < side w ((1+w)*B) A) :
    0 ≤ side w (A+z*(1+w)*B) A ∧ 0 < side w ((1+w)*A) (A+z*(1+w)*B) := by
  have hn : A ≠ 0 := by
    intro he
    simp [he,side] at hb
  have hs : 0 < A.re^2+A.im^2 := by
    by_cases h : A.re=0
    · have hf : A.im ≠ 0 := fun hi => hn (Complex.ext h hi)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hf)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  have h₁ := mul_nonneg hz hb.le
  have h₂ := mul_nonneg (mul_nonneg hz (add_nonneg (sq_nonneg (1+w.re)) (sq_nonneg w.im))) ha
  simp only [side,Complex.add_im,Complex.add_re,Complex.one_im,Complex.one_re,
    Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re] at h₁ h₂ ⊢
  exact ⟨by linarith only [h₁],by linarith only [h₂,mul_pos (sq_pos_of_ne_zero hw) hs]⟩

end Stem

end Patterns.Weighted.AxisFlow
