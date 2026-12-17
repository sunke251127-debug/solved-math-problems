import Patterns.FourCapacity
import Mathlib.Analysis.Complex.Basic

/-! An individual real root costs one unit of order. A nonreal
conjugate pair of real part at most 1/2 costs three. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

open scoped ComplexConjugate

def factor (t : ℝ) (z : ℂ) : ℂ := 1+(1-z)*(1+(t:ℂ))

def box (z : ℂ) : ℝ[X] :=
  let a := 1-z.re
  let b := a^2+z.im^2
  quadratic (1+2*a+b) (2*(a+b)) b

theorem factor_real {z : ℂ} (hz : conj z=z) (t : ℝ) :
    Complex.ofReal (eval t (linear (2-z.re) (1-z.re)))=factor t z := by
  have he : z=(z.re:ℂ) := Complex.ext rfl (Complex.conj_eq_iff_im.mp hz)
  simp only [linear,eval_add,eval_C,eval_mul,eval_X]
  unfold factor
  push_cast
  conv => rhs; rw [he]
  ring

theorem factor_pair (z : ℂ) (t : ℝ) :
    Complex.ofReal (eval t (box z))=factor t z*factor t (conj z) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    simp [box,quadratic,linear,factor,Complex.mul_re,Complex.mul_im]
    ring
  · rw [Complex.ofReal_im]
    simp [factor,Complex.mul_re,Complex.mul_im]
    ring

theorem box_good {z : ℂ} (hz : z.re ≤ 1/2) : Good 3 (box z) := by
  let a := 1-z.re
  let b := z.im
  have ha : 1/2 ≤ a := by unfold a; linarith
  have hp : 0 < a := by linarith
  change Good 3 (quadratic (1+2*a+(a^2+b^2)) (2*(a+(a^2+b^2))) (a^2+b^2))
  apply Good.quadratic (by positivity) (by positivity) (by positivity)
  have he : 3 ≤ 4*(a^2+a) := by nlinarith
  linarith only [sq_nonneg (a^2+a-b^2),mul_le_mul_of_nonneg_right he (sq_nonneg b)]

end Patterns.Four
