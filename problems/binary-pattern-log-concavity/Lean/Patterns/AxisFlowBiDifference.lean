import Patterns.AxisFlowBiPlus

/-!
# Extracting one degree of a difference of series

Only one coefficient of the original sequence is visible after
multiplication by a homogeneous polynomial. Both coordinate axes,
including their common origin, follow from the same identity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def difference (f : Coeffs) : Series := up f-along f

theorem difference_minor (f : Coeffs) : difference f=minor Conv.point f := by
  rw [difference,minor,along_point,up_point,one_mul,mul_one]

theorem entry_difference (f : Coeffs) (i j : ℕ) :
    entry (difference f) i j = f (i+j)*entry (delta (i+j)) i j := by
  rw [difference_minor,entry_minor,entry_delta]
  simp only [Conv.point]
  by_cases hi : i=0
  · subst i
    by_cases hj : j=0
    · subst j; simp
    simp [hj]
  by_cases hj : j=0
  · subst j
    simp [hi]
  simp [hi,hj]

theorem good_difference (hf : ∀ n, 0 ≤ f n) : Good (difference f) := by
  constructor
  · intro i j
    rw [difference_minor,entry_minor,entry_minor]
    ring
  intro i j hij
  rw [entry_difference]
  exact mul_nonneg (hf _) ((good_delta _).pos i j hij)

theorem entry_difference_mul (f : Coeffs) (i j d : ℕ)
    (hs : ∀ a b, a+b ≠ d → entry S a b=0) :
    entry (difference f*S) i j =
      f (i+j-d)*entry (delta (i+j-d)*S) i j := by
  rw [entry_mul,entry_mul,mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  by_cases h : i-a+(j-b)=d
  · rw [entry_difference,show a+b=i+j-d by omega,mul_assoc]
  rw [hs _ _ h,mul_zero,mul_zero,mul_zero]

end Bi

end Patterns.Weighted.AxisFlow
