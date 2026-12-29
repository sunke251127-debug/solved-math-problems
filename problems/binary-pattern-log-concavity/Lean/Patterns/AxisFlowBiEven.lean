import Patterns.AxisFlowBiSkew

/-!
# Even pure-power differences

On the side i < j a negative term in the binomial difference
would require a coefficient further from the middle to be larger.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem stride_even_order (hs : i+j=2*d+2*m) (hij : i < j) :
    stride m (2*d) i ≤ stride m 0 i := by
  by_cases h : 2*d ≤ i ∧ (i-2*d)%2=0
  · rw [stride_hit m (show i=2*d+2*((i-2*d)/2) by omega),
        stride_hit m (show i=0+2*(i/2) by omega)]
    exact bin_inward (by omega) (by omega)
  rw [stride_skip m h]
  exact stride_nn _ _ _

theorem good_even_jump (d m : ℕ) : Good (delta (2*d)*jump^m) := by
  refine ⟨(good_delta _).skew_power m,?_⟩
  intro i j hij
  rw [entry_delta_pow]
  split
  · rename_i hs
    exact sub_nonneg.mpr (stride_even_order hs hij)
  exact le_rfl

theorem entry_twinned (m i j : ℕ) :
    entry (together*jump^m) i j =
      if i+j=2*m+1 then bin m (i/2) else 0 := by
  have hx := entry_shift_pow 1 0 m i j
  have hy := entry_shift_pow 0 1 m i j
  rw [pow_one,pow_zero,mul_one,show 1+0+2*m=2*m+1 by omega] at hx
  rw [pow_one,pow_zero,one_mul,show 0+1+2*m=2*m+1 by omega] at hy
  rw [together,add_mul,entry_add,hx,hy]
  split
  · by_cases he : i%2=0
    · rw [stride_skip m (by omega : ¬(1 ≤ i ∧ (i-1)%2=0)),
        stride_hit m (show i=0+2*(i/2) by omega),zero_add]
    rw [stride_hit m (show i=1+2*(i/2) by omega),
      stride_skip m (by omega : ¬(0 ≤ i ∧ (i-0)%2=0)),add_zero]
  rw [add_zero]

theorem stable_twinned (m : ℕ) : Stable (together*jump^m) := by
  apply Balanced.stable
  constructor
  · intro i j
    rw [entry_twinned,entry_twinned,Nat.add_comm j i]
    split
    · exact bin_reflect (by omega)
    rfl
  · intro i j
    rw [entry_twinned]
    split
    · exact bin_nn _ _
    exact le_rfl
  intro i j d hi
  rw [entry_twinned,entry_twinned,show i+(j+d)=i+d+j by omega]
  split
  · exact bin_inward (by omega) (by omega)
  exact le_rfl

end Bi

end Patterns.Weighted.AxisFlow
