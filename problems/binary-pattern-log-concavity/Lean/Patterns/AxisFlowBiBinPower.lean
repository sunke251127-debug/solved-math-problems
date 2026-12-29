import Patterns.AxisFlowBiBin

/-!
# A shifted coefficient of a quadratic power

For each total degree at most one summand in the binomial theorem
contributes. The stride convention removes the second cutoff.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem entry_bin_term (m r i j : ℕ) :
    entry ((xx^2)^r*(yy^2)^(m-r)*(m.choose r:Series)) i j =
      if i=2*r ∧ j=2*(m-r) then bin m r else 0 := by
  rw [mul_comm _ (m.choose r:Series),entry_nat,← pow_mul,← pow_mul,entry_monomial]
  split <;> simp [bin]

theorem entry_jump_pow (m i j : ℕ) :
    entry (jump^m) i j=if i+j=2*m then stride m 0 i else 0 := by
  rw [jump,add_pow,entry_sum]
  simp only [entry_bin_term]
  by_cases h : i+j=2*m ∧ i%2=0
  · rw [if_pos h.1,sum_eq_single_of_mem (i/2)
      (mem_range.mpr (by omega : i/2 < m+1))]
    · rw [if_pos (show i=2*(i/2) ∧ j=2*(m-i/2) by omega)]
      exact (stride_hit m (by omega : i=0+2*(i/2))).symm
    intro r _ hr
    rw [if_neg (show ¬(i=2*r ∧ j=2*(m-r)) by omega)]
  rw [sum_eq_zero]
  · split
    · exact (stride_skip m (by omega)).symm
    rfl
  intro r hr
  have ht := mem_range.mp hr
  rw [if_neg (show ¬(i=2*r ∧ j=2*(m-r)) by omega)]

theorem entry_shift_pow (a b m i j : ℕ) :
    entry (xx^a*yy^b*jump^m) i j =
      if i+j=a+b+2*m then stride m a i else 0 := by
  rw [mul_assoc,entry_x]
  simp only [entry_y,entry_jump_pow]
  by_cases ha : a ≤ i
  · rw [if_pos ha]
    by_cases hb : b ≤ j
    · rw [if_pos hb,show (i-a+(j-b)=2*m)=(i+j=a+b+2*m) from propext (by omega)]
      simp only [stride,Nat.zero_le,Nat.sub_zero,ha]
    rw [if_neg hb]
    split
    · exact (stride_out (by omega)).symm
    rfl
  rw [if_neg ha,stride_skip m (by omega : ¬(a ≤ i ∧ (i-a)%2=0)),ite_self]

end Bi

end Patterns.Weighted.AxisFlow
