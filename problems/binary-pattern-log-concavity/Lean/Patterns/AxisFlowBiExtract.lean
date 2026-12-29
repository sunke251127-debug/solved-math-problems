import Patterns.AxisFlowBiDifference

/-!
# Extracting adjacent layers without a cutoff

The quadratic and cubic parts have total degrees differing by one.
At odd degrees the two extracted coefficients therefore come from
consecutive entries of the univariate row.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem difference_power (f : Coeffs) (i j m : ℕ) :
    entry (difference f*jump^m) i j =
      f (i+j-2*m)*entry (delta (i+j-2*m)*jump^m) i j := by
  apply entry_difference_mul
  intro a b h
  rw [entry_jump_pow,if_neg h]

theorem difference_reserve (f : Coeffs) (i j n : ℕ) :
    entry (difference f*reserve n) i j =
      f (i+j-(3+2*n))*entry (delta (i+j-(3+2*n))*reserve n) i j := by
  apply entry_difference_mul
  intro a b h
  rw [entry_reserve,if_neg h]

structure Rise (f : Coeffs) : Prop where
  nn : ∀ n, 0 ≤ f n
  start : f 1=0
  odd : ∀ l, f (2*l+1) ≤ 2*f (2*l)

theorem Rise.good (hf : Rise f) : Good (difference f) := good_difference hf.nn

theorem Rise.reserve_nn (hf : Rise f) (n : ℕ) (hij : i < j) :
    0 ≤ entry (difference f*reserve n) i j :=
  (hf.good.mul (stable_reserve n)).pos i j hij

end Bi

end Patterns.Weighted.AxisFlow
