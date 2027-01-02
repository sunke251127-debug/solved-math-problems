import Patterns.AxisFlowBiCrossPoly
import Mathlib.Data.Nat.Choose.Sum

/-!
# Binomial coefficients with origin shifts

Keep all indices natural. A shifted coefficient vanishes below its
starting exponent and beyond the last step, and also at the unused parity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def bin (m i : ℕ) : ℝ := (m.choose i:ℝ)

theorem bin_nn (m i : ℕ) : 0 ≤ bin m i := Nat.cast_nonneg _

theorem bin_out (hi : m < i) : bin m i=0 := by
  rw [bin,Nat.choose_eq_zero_of_lt hi,Nat.cast_zero]

theorem bin_reflect (hi : i+j=m) : bin m i=bin m j := by
  rw [bin,bin,Nat.choose_symm_of_eq_add hi.symm]

theorem bin_up (hi : i ≤ j) (hj : j ≤ m/2) : bin m i ≤ bin m j := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    apply (ih (by omega)).trans
    exact Nat.cast_le.mpr (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem bin_inward (hi : i ≤ j) (hj : i+j ≤ m) : bin m i ≤ bin m j := by
  by_cases h : j ≤ m/2
  · exact bin_up hi h
  rw [bin_reflect (show j+(m-j)=m by omega)]
  exact bin_up (by omega) (by omega)

def stride (m a i : ℕ) : ℝ :=
  if a ≤ i ∧ (i-a)%2=0 then bin m ((i-a)/2) else 0

theorem stride_nn (m a i : ℕ) : 0 ≤ stride m a i := by
  rw [stride]
  split
  · exact bin_nn _ _
  exact le_rfl

theorem stride_out (h : a+2*m < i) : stride m a i=0 := by
  rw [stride]
  split
  · exact bin_out (by omega)
  rfl

theorem stride_hit (m : ℕ) (h : i=a+2*b) : stride m a i = bin m b := by
  rw [stride,if_pos (by omega),show (i-a)/2=b by omega]

theorem stride_skip (m : ℕ) (h : ¬(a ≤ i ∧ (i-a)%2=0)) : stride m a i=0 :=
  if_neg h

end Bi

end Patterns.Weighted.AxisFlow
