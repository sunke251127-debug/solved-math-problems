import Patterns.AxisFlowFibreOddTest

/-!
# Two estimates from the excess at even indices

The first inequality is log-concavity in the upper argument.
The second records that the excess over minimum length is
at least two.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

theorem shift_lc {h : ℕ} (hn : n=a+1+s+h) (hh : 1 ≤ h) :
    shifted n s a*shifted n s (a+2) ≤ shifted n s (a+1)^2 := by
  have ht : 0 < (h:ℝ) := by exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (show 0 < ((h:ℝ)+1)*(s+h:ℝ) by positivity)
  rw [shift_product hn]
  exact mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) s])
    (sq_nonneg _)

theorem even_binomial {h : ℕ} (hn : n=a+1+s+h) (hh : 2 ≤ h) (hs : s ≤ 2*i+3) :
    2*shifted n s (a+1) ≤ (2*(i:ℝ)+5)*shifted n s (a+2) := by
  have ht : 2 ≤ (h:ℝ) := by exact_mod_cast hh
  have hc : (s:ℝ) ≤ 2*i+3 := by exact_mod_cast hs
  have hu : 2*((s:ℝ)+h) ≤ (2*(i:ℝ)+5)*h := by
    linarith only [hc,mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*(i:ℝ)+3 by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ) by linarith)
  linarith only [congrArg (2 * ·) (adjacent_choose hn).2,
    mul_le_mul_of_nonneg_right hu (shift_nn n s (a+2))]

end Fibre

end Patterns.Weighted.AxisFlow
