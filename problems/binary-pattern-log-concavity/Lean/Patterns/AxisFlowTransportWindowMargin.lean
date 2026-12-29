import Patterns.AxisFlowTransportWindowTwo

/-!
# Size of the gain in the product

The individual gains are nonnegative from order four.
Use a quarter of the first gain in the second factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_cost_range (p : ℕ) : 13/10 ≤ windowCost p ∧ windowCost p ≤ 3/2 := by
  unfold windowCost
  split
  · norm_num
  split <;> norm_num

theorem window_gain_nn (hs : 4 ≤ s) (p : ℕ) : 0 ≤ windowGain p s := by
  have hs' : (4:ℝ) ≤ s := by exact_mod_cast hs
  rw [windowGain,sub_nonneg,div_le_iff₀ (by linarith : 0 < (s:ℝ)-1)]
  linarith only [hs',mul_le_mul_of_nonneg_right (window_cost_range p).2
    (Nat.cast_nonneg (α:=ℝ) s)]

theorem window_margin_nn (hs : 4 ≤ s) (p : ℕ) : 0 ≤ windowMargin p s := by
  rw [windowMargin]
  linarith only [window_gain_nn hs p,(window_cost_range p).2]

theorem window_margin_le (hs : 4 ≤ s) (p : ℕ) : windowMargin p s ≤ 1 := by
  have hs' : (4:ℝ) ≤ s := by exact_mod_cast hs
  have hh : windowCost p ≤ windowCost p*s/((s:ℝ)-1) := by
    rw [le_div_iff₀ (by linarith : 0 < (s:ℝ)-1)]
    linarith only [window_cost_pos p]
  rw [windowMargin,windowGain]
  linarith only [hh,(window_cost_range p).1]

end Patterns.Weighted.AxisFlow
