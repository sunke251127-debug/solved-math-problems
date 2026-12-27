import Patterns.DimerSignTop
import Patterns.DimerSignDet

/-!
# The highest possible determinant coefficient

The boundary multiplier disappears at this degree. For odd row
length the product of the neighbors supplies the entire term.
At even length only the square of the middle row contributes.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {N w l t : ℤ} {f g : ℤ → ℝ}

theorem sparse (h : ∀ i, f i ≠ 0 → g (t-i) = 0) : convolve t f g = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases he : f i = 0
  · rw [he,zero_mul]
  rw [h i he,mul_zero]

theorem top_odd (hl : 0 ≤ l) (s : ℕ) (e : ℝ)
    (hw : w=N-(s+1:ℕ)-l-1) :
    detAt N s (2*l+1) e (2*l+1) = -(D s (w+2) * D (s+2) (w-1)) := by
  rw [det_high (by omega : 2*l+1-1 < 2*l+1),part,add_zero,
    show 2*l+1+1=2*(l+1) by omega,add_sub_cancel_right]
  have he : convolve (2*l+1) (coef N (s+1) (2*l+1)) (coef N (s+1) (2*l+1)) = 0 := by
    apply sparse
    intro i hi
    have := (coef_bounds hi).2
    exact coef_out _ _ (by omega)
  rw [he,zero_sub,last_pair hl (by omega : 0 ≤ l+1) (by omega : 2*l+1=l+(l+1))]
  · rw [coef,coef,last_even hl,last_even (by omega : 0 ≤ l+1),one_mul,one_mul,
      show N-s-2*l+l=w+2 by omega,show N-(s+2:ℕ)-2*(l+1)+(l+1)=w-1 by omega]
  · intro i hi
    have := (coef_bounds hi).2
    omega
  intro i hi
  have := (coef_bounds hi).2
  omega

theorem top_square (hl : 0 ≤ l) (s : ℕ) (e : ℝ)
    (hw : w=N-(s+1:ℕ)-l) :
    detAt N s (2*l) e (2*l) = D (s+1) w ^ 2 := by
  rw [det_high (by omega : 2*l-1 < 2*l),part,add_zero]
  have he : convolve (2*l) (coef N s (2*l-1)) (coef N (s+2) (2*l+1)) = 0 := by
    apply sparse
    intro i hi
    have := (coef_bounds hi).2
    exact coef_out _ _ (by omega)
  rw [he,sub_zero,last_pair hl hl (by omega : 2*l=l+l)]
  · rw [coef,last_even hl,one_mul,show N-(s+1:ℕ)-2*l+l=w by omega,sq]
  · intro i hi
    have := (coef_bounds hi).2
    omega
  intro i hi
  have := (coef_bounds hi).2
  omega

end Patterns.Weighted.DimerSign
