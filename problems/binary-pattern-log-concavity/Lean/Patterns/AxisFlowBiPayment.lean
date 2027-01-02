import Patterns.AxisFlowBiCubicParity

/-!
# Two lower bounds from the cubic layer

At a position with a negative contribution, the shift by the even
difference releases at least twice the required binomial coefficient.
The two formulas cover the odd and even positions separately.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem cubic_odd_gain (hl : 1 ≤ l) (h : 2*b+l ≤ n) :
    2*bin (n+1) b ≤ ((n+1:ℕ):ℝ)*(cubicVal n (2*(b+l)+1)-cubicVal n (2*b+1)) := by
  have h₁ : bin n b ≤ bin n (b+l) := bin_inward (by omega) (by omega)
  have h₂ : bin n b ≤ previous n (b+l) := by
    rw [previous,if_neg (by omega : b+l ≠ 0)]
    exact bin_inward (by omega) (by omega)
  rw [cubic_odd,cubic_odd]
  have hn : 0 ≤ ((n+1:ℕ):ℝ) := Nat.cast_nonneg _
  linarith only [bin_gap (by omega : 2*b ≤ n),
    mul_le_mul_of_nonneg_left h₁ hn,mul_le_mul_of_nonneg_left h₂ hn]

theorem cubic_even_gain (h : 2*b ≤ n) :
    2*bin (n+1) b ≤ ((n+1:ℕ):ℝ)*(cubicVal n (2*(b+1))-cubicVal n (2*b)) := by
  have h₁ : previous n b ≤ bin n (b+1) := previous_le (by omega) (by omega)
  rw [cubic_even,cubic_even,previous_next]
  have hn : 0 ≤ ((n+1:ℕ):ℝ) := Nat.cast_nonneg _
  linarith only [bin_gap h,mul_le_mul_of_nonneg_left h₁ hn]

theorem reserve_odd (hl : 1 ≤ l) (hij : i < j) (hs : i+j=2*l+3+2*n)
    (hi : i=2*l+1+2*b) :
    2*bin (n+1) b ≤ entry (delta (2*l)*reserve n) i j := by
  rw [entry_delta_reserve (by omega) (by omega) hs,
    show i-2*l=2*b+1 by omega,show i=2*(b+l)+1 by omega]
  exact cubic_odd_gain hl (by omega)

theorem reserve_even (hij : i < j) (hs : i+j=2+3+2*n) (hi : i=2+2*b) :
    2*bin (n+1) b ≤ entry (delta 2*reserve n) i j := by
  rw [entry_delta_reserve (by omega) (by omega) hs,
    show i-2=2*b by omega,show i=2*(b+1) by omega]
  exact cubic_even_gain (by omega)

end Bi

end Patterns.Weighted.AxisFlow
