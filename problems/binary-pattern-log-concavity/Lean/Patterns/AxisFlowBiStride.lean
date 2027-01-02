import Patterns.AxisFlowBiCorrection

/-!
# Inward comparison in one parity class

Two translated binomial rows are ordered up to the midpoint of
their centers. Moving both offsets by one also relates adjacent
entries without a choice of parity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem stride_le (m i : ℕ) {a b : ℕ} (hab : a ≤ b)
    (hp : a%2=b%2) (hc : 2*i ≤ 2*m+a+b) :
    stride m b i ≤ stride m a i := by
  by_cases h : b ≤ i ∧ (i-b)%2=0
  · rw [stride_hit m (show i=b+2*((i-b)/2) by omega),
        stride_hit m (show i=a+2*((i-a)/2) by omega)]
    exact bin_inward (by omega) (by omega)
  rw [stride_skip m h]
  exact stride_nn _ _ _

theorem stride_next (m a i : ℕ) : stride m (a+1) (i+1) = stride m a i := by
  simp [stride]

theorem entry_pair_pow (a d m i j : ℕ) :
    entry (joint^a*delta d*jump^m) i j =
      if i+j=2*a+d+2*m then stride m a i-stride m (a+d) i else 0 := by
  have he : joint^a*delta d=xx^a*yy^(a+d)-xx^(a+d)*yy^a := by
    rw [joint,delta,mul_pow,pow_add,pow_add]
    ring
  rw [he,sub_mul,entry_sub,entry_shift_pow,entry_shift_pow,
      show a+(a+d)+2*m=2*a+d+2*m by omega,
      show a+d+a+2*m=2*a+d+2*m by omega]
  split <;> ring

end Bi

end Patterns.Weighted.AxisFlow
