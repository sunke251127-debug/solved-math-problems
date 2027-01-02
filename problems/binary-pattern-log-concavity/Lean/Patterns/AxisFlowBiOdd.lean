import Patterns.AxisFlowBiExtract

/-!
# Compensating the negative odd shift

The subtracted shift is the only possible source of a negative
coefficient. An odd position can cost at most twice the corresponding
even weight, exactly the amount supplied by one cubic layer.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem Rise.odd_gain (hf : Rise f) (hl : 1 ≤ l) (hij : i < j)
    (hs : i+j=2*l+3+2*n) :
    0 ≤ f (2*l+1)*entry (delta (2*l+1)*jump^(n+1)) i j+
      f (2*l)*entry (delta (2*l)*reserve n) i j := by
  rw [entry_delta_pow,if_pos (by omega : i+j=2*l+1+2*(n+1))]
  by_cases h : 2*l+1 ≤ i ∧ (i-(2*l+1))%2=0
  · let b := (i-(2*l+1))/2
    have hi : i=2*l+1+2*b := by dsimp [b]; omega
    rw [stride_hit (n+1) hi]
    linarith only [mul_nonneg (hf.nn (2*l+1)) (stride_nn (n+1) 0 i),
      mul_le_mul_of_nonneg_right (hf.odd l) (bin_nn (n+1) b),
      mul_le_mul_of_nonneg_left (reserve_odd hl hij hs hi) (hf.nn (2*l))]
  rw [stride_skip _ h,sub_zero]
  have hg : Good (delta (2*l)*reserve n) := (good_delta _).mul (stable_reserve n)
  exact add_nonneg (mul_nonneg (hf.nn _) (stride_nn _ _ _))
    (mul_nonneg (hf.nn _) (hg.pos i j hij))

theorem Rise.first (hf : Rise f) (n : ℕ) : Good (difference f*firstTwo n) := by
  have hg : Good (difference f*reserve n) := hf.good.mul (stable_reserve n)
  change Good (difference f*(jump^(n+1)+reserve n))
  rw [mul_add]
  refine ⟨(hf.good.skew_power _).add hg.skew,?_⟩
  intro i j hij
  rw [entry_add,difference_power]
  let d := i+j-2*(n+1)
  have hd' : d=i+j-2*(n+1) := rfl
  by_cases he : d%2=0
  · rw [show i+j-2*(n+1)=2*(d/2) by omega]
    exact add_nonneg (mul_nonneg (hf.nn _) ((good_even_jump _ _).pos i j hij)) (hg.pos i j hij)
  by_cases hd : d=1
  · rw [show i+j-2*(n+1)=1 from hd,hf.start,zero_mul,zero_add]
    exact hg.pos i j hij
  let l := d/2
  have hl : l=d/2 := rfl
  have hs : i+j=2*l+3+2*n := by omega
  rw [difference_reserve,show i+j-2*(n+1)=2*l+1 by omega,show i+j-(3+2*n)=2*l by omega]
  exact hf.odd_gain (by omega) hij hs

theorem Rise.strong (hf : Rise f) : StrongRun (difference f) :=
  closed_good.full hf.good hf.first

end Bi

end Patterns.Weighted.AxisFlow
