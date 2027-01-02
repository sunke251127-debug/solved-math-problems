import Patterns.AxisFlowFibreBase

/-!
# Shifting the second row in a ratio comparison

Use only the kernel property of the first row and the sign
of the second. If the left product is positive, the earlier
coefficient used for division is positive as well.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

theorem ordered_delay (h : Precedes F G) (hf : Kernel F) (hg : ∀ i, 0 ≤ G i)
    (d : ℕ) : Precedes F (delay G d) := by
  intro i j hij
  unfold delay
  by_cases ht : 0 < F j*G (i-d)
  · have hx := pos_of_mul_pos_left (ht.trans_le (h (i-d) j (by omega))) (hg _)
    have hl := hf.to_delay d i j hij
    apply le_of_mul_le_mul_left _ hx
    unfold delay at hl
    linarith only [mul_le_mul_of_nonneg_right (h (i-d) (j-d) (by omega)) (hf.nn i),
      mul_le_mul_of_nonneg_right hl (hg (i-d))]
  exact (le_of_not_gt ht).trans (mul_nonneg (hf.nn _) (hg _))

theorem ordered_cap (h : Precedes F G) (hf : Kernel F) (hg : Kernel G)
    (p : ℕ) : Precedes F (capped p ⊛ G) := by
  intro i j hij
  rw [bounded_sum _ _ hg.zero,bounded_sum _ _ hg.zero,mul_sum,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [show i-1-a=i-(a+1) by omega,show j-1-a=j-(a+1) by omega]
  exact ordered_delay h hf hg.nn (a+1) i j hij

end Fibre

end Patterns.Weighted.AxisFlow
