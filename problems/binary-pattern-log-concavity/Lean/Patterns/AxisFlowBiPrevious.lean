import Patterns.AxisFlowBiSecond

/-!
# A difference between adjacent binomial coefficients

The previous entry is zero at the lower endpoint. Multiplying the
difference by the row number pays for one coefficient in the next row
up to the middle of the current row.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def previous (n b : ℕ) : ℝ := if b=0 then 0 else bin n (b-1)

theorem previous_next (n b : ℕ) : previous n (b+1)=bin n b := by
  simp [previous]

theorem previous_le (h : b ≤ k+1) (hk : k+b ≤ n+1) : previous n b ≤ bin n k := by
  cases b with
  | zero => simpa [previous] using bin_nn n k
  | succ b =>
    rw [previous_next]
    exact bin_inward (by omega) (by omega)

theorem bin_pascal (n b : ℕ) : bin (n+1) b=bin n b+previous n b := by
  cases b with
  | zero => simp [bin,previous]
  | succ b =>
    rw [previous_next,bin,bin,bin,Nat.choose_succ_succ',Nat.cast_add,add_comm]

theorem previous_count (n b : ℕ) :
    ((n+1:ℕ):ℝ)*previous n b=(b:ℝ)*bin (n+1) b := by
  cases b with
  | zero => simp [previous]
  | succ b =>
    rw [previous_next,bin,bin,mul_comm ((b+1:ℕ):ℝ)]
    exact_mod_cast Nat.add_one_mul_choose_eq n b

theorem bin_gap (h : 2*b ≤ n) :
    bin (n+1) b ≤ ((n+1:ℕ):ℝ)*(bin n b-previous n b) := by
  have hi : 2*(b:ℝ)+1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (by omega : 2*b+1 ≤ n+1)
  have hp : ((n+1:ℕ):ℝ)*bin (n+1) b=((n+1:ℕ):ℝ)*(bin n b+previous n b) :=
    congrArg (fun x : ℝ => ((n+1:ℕ):ℝ)*x) (bin_pascal n b)
  linarith only [hp,previous_count n b,mul_le_mul_of_nonneg_right hi (bin_nn (n+1) b)]

end Bi

end Patterns.Weighted.AxisFlow
