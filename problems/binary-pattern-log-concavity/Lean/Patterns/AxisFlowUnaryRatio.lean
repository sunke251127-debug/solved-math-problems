import Patterns.AxisFlowUnaryPrice

/-!
# A contraction of the summands

The exact matching ratio and the increment in the
number of free positions are applied together. Once
no more dimers fit the next summand is zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {s r j i a b n k m d l : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem unary_ratio (hk : 1000000000000000000 ≤ k)
    (hz : 0 ≤ z) (ht : z ≤ 1187800) (hs : s ≤ k+2) (hr : k-2 ≤ r)
    (hd : r ≤ 2*d+6006) (hn : n+d=a+s+r) (hi : d ≤ i) :
    unaryPart s n r a z (i+1) ≤ (1/5500)*unaryPart s n r a z i := by
  by_cases hh : 2*(i+1) ≤ r
  case neg =>
    rw [unaryPart,over (by omega : r < 2*(i+1)),mul_zero]
    exact mul_nonneg (by norm_num) (unary_nonneg hz _ _ _ _ _)
  let l := i-d
  have hp := unary_price_nat hk hz ht hs hr hh (by omega) (show l ≤ 6006 by omega)
  have hq : 0 < ((r-i:ℕ):ℝ)*((i:ℝ)+1) := by
    have hh' : 0 < r-i := by omega
    positivity
  rw [unaryPart,unaryPart,unary_core (show n+(i+1)=a+s+r+(l+1) by omega),
    unary_core (show n+i=a+s+r+l by omega),pow_succ]
  apply le_of_mul_le_mul_left _ hq
  have h₁ := mul_le_mul_of_nonneg_left (unary_slack s l)
    (show 0 ≤ ((r-i:ℕ):ℝ)*((i:ℝ)+1)*((r-(i+1)).choose (i+1):ℝ)*z^i*z by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hp
    (show 0 ≤ ((r-i).choose i:ℝ)*((s+l).choose l:ℝ)*z^i by positivity)
  rw [unary_pair hh] at h₁
  have h₃ := congrArg (fun b : ℝ => b*z^i*z*((s+(l+1)).choose (l+1):ℝ)) (unary_pair hh)
  linear_combination h₃ + h₁ + h₂/5500

end Patterns.Weighted.AxisFlow
