import Patterns.AxisFlowBiPayment

/-!
# The positive interior first difference

After multiplication by a quadratic power, the only subtracted shift
has offset two. The even-position bound pays for it using the reserved
cubic attached to the second difference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def plusPair : Series := delta 2+2*(joint*delta 1)

theorem good_plus : Good plusPair :=
  (good_delta 2).add (Good.left stable_two (Good.left stable_joint (good_delta 1)))

theorem pair_gain (n : ℕ) (hij : i < j) :
    0 ≤ 2*entry (joint*delta 1*jump^(n+1)) i j+entry (delta 2*reserve n) i j := by
  have hg : Good (delta 2*reserve n) := (good_delta _).mul (stable_reserve n)
  have he := entry_pair_pow 1 1 (n+1) i j
  rw [pow_one,show 2*1+1+2*(n+1)=2+3+2*n by omega,show (1:ℕ)+1=2 by decide] at he
  rw [he]
  split
  · rename_i hs
    by_cases h : 2 ≤ i ∧ (i-2)%2=0
    · have hi : i=2+2*((i-2)/2) := by omega
      rw [stride_hit _ hi]
      linarith only [stride_nn (n+1) 1 i,reserve_even hij hs hi]
    rw [stride_skip _ h,sub_zero]
    exact add_nonneg (mul_nonneg (by norm_num) (stride_nn _ _ _)) (hg.pos i j hij)
  rw [mul_zero,zero_add]
  exact hg.pos i j hij

theorem plus_test (n : ℕ) : Good (plusPair*firstTwo n) := by
  have hg : Good (plusPair*reserve n) := good_plus.mul (stable_reserve n)
  change Good (plusPair*(jump^(n+1)+reserve n))
  rw [mul_add]
  refine ⟨(good_plus.skew_power _).add hg.skew,?_⟩
  intro i j hij
  have h₁ : 0 ≤ entry (delta 2*jump^(n+1)) i j := (good_even_jump 1 (n+1)).pos i j hij
  have h₂ : 0 ≤ entry (joint*delta 1*reserve n) i j :=
    ((Good.left stable_joint (good_delta 1)).mul (stable_reserve n)).pos i j hij
  simp only [plusPair,two_mul,add_mul,entry_add]
  linarith only [h₁,h₂,pair_gain n hij]

theorem strong_plus : StrongRun plusPair := closed_good.full good_plus plus_test

end Bi

end Patterns.Weighted.AxisFlow
