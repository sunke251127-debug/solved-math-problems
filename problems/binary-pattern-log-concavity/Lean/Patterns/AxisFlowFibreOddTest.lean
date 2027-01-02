import Patterns.AxisFlowFibreOddRatio

/-!
# Odd rows in the support range

The binomial ratios turn the odd excess into a square
of the two delays of the one ordinary tile.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

theorem odd_binomial {h : ℕ} (hi : 2 ≤ i) (hh : 1 ≤ h)
    (hs : s ≤ 2*i+2) (hn : n=a+1+s+h) :
    6*(shifted n s a*shifted n s (a+2)) ≤
    ((i:ℝ)+1)*(shifted n s (a+1)+shifted n s (a+2))^2 := by
  let D := (s:ℝ)+h
  have ha : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hd : 0 < D := by unfold D; linarith [Nat.cast_nonneg (α:=ℝ) s]
  have hx : D*(shifted n s (a+1)+shifted n s (a+2)) =
      (D+h)*shifted n s (a+1) := by
    rw [mul_add,(show D*shifted n s (a+2)=h*shifted n s (a+1) from (adjacent_choose hn).2)]
    ring
  have hy : ((h:ℝ)+1)*D*(shifted n s a*shifted n s (a+2)) =
      (D+1)*h*shifted n s (a+1)^2 := shift_product hn
  have hz : 6*D*(D+1)*h ≤ ((i:ℝ)+1)*(D+h)^2*(h+1) := odd_ratio hi hh hs
  apply le_of_mul_le_mul_left _ (show 0 < ((h:ℝ)+1)*D^2 by positivity)
  calc
    _ = 6*D*(((h:ℝ)+1)*D*(shifted n s a*shifted n s (a+2))) := by ring
    _ = (6*D*(D+1)*h)*shifted n s (a+1)^2 := by rw [hy]; ring
    _ ≤ _ := by
      have hu := mul_le_mul_of_nonneg_right hz (sq_nonneg (shifted n s (a+1)))
      rw [show ((h:ℝ)+1)*D^2*(((i:ℝ)+1)*(shifted n s (a+1)+shifted n s (a+2))^2) =
        ((i:ℝ)+1)*(h+1)*(D*(shifted n s (a+1)+shifted n s (a+2)))^2 by ring,hx]
      linarith only [hu]

end Fibre

end Patterns.Weighted.AxisFlow
