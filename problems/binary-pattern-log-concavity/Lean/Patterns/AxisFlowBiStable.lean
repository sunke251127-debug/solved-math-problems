import Patterns.AxisFlowBiSide

/-!
# Positive combinations and products of sign-preserving factors

The multiplier test composes by associativity. The weaker conclusion
can be used after any further product of such multipliers.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem Stable.zero : Stable 0 := by
  intro F _
  rw [mul_zero]
  exact Good.zero

theorem Stable.one : Stable 1 := by
  intro F hf
  rwa [mul_one]

theorem Stable.add (ha : Stable A) (hb : Stable B) : Stable (A+B) := by
  intro F hf
  rw [mul_add]
  exact (hf.mul ha).add (hf.mul hb)

theorem Stable.mul (ha : Stable A) (hb : Stable B) : Stable (A*B) := by
  intro F hf
  rw [← mul_assoc]
  exact (hf.mul ha).mul hb

theorem Stable.const (hx : 0 ≤ x) : Stable (scalar x) := by
  intro F hf
  rw [mul_comm]
  exact hf.scale hx

theorem Stable.pow (ha : Stable A) (n : ℕ) : Stable (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Stable.one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem Stable.nat (n : ℕ) : Stable (n:Series) := by
  simpa only [map_natCast] using Stable.const (Nat.cast_nonneg (α:=ℝ) n)

theorem Weak.add (hf : Weak F) (hg : Weak G) : Weak (F+G) := by
  intro S hs i j hij
  rw [add_mul,entry_add]
  exact add_nonneg (hf S hs i j hij) (hg S hs i j hij)

theorem Weak.mul (hf : Weak F) (hs : Stable S) : Weak (F*S) := by
  intro T ht i j hij
  rw [mul_assoc]
  exact hf _ (hs.mul ht) i j hij

theorem Weak.left (hs : Stable S) (hf : Weak F) : Weak (S*F) := by
  rw [mul_comm]
  exact hf.mul hs

theorem apart_of_minor (h : Weak (minor f g)) : Apart f g := by
  intro i j hij
  have he := h 1 Stable.one i j hij
  rwa [mul_one,entry_minor,sub_nonneg] at he

end Bi

end Patterns.Weighted.AxisFlow
