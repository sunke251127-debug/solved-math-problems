import Patterns.AxisFlowRowScaled

/-!
# The interior sum for one ordinary tile

Pair reflected lengths. Log-concavity of the shifted
binomial sequence gives the same lower bound for every
pair, even at the edge of the support.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer RowNewton

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WideRow

def inside (p n s a : ℕ) := ∑ j ∈ range (p-1), shifted n s (a+j+1)

theorem inside_nn (p n s a : ℕ) : 0 ≤ inside p n s a :=
  sum_nonneg (fun _ _ => Fibre.shift_nn _ _ _)

theorem parts_sum (hp : 1 ≤ p) (n s a : ℕ) :
    (∑ j ∈ range p, shifted n s (a+j+1))=inside p n s a+shifted n s (a+p) := by
  unfold inside
  conv_lhs => rw [show p=p-1+1 by omega,sum_range_succ]
  rw [show a+(p-1)+1=a+p by omega]

theorem reflected (m : Model Z) (h : Fibre.SmoothPath p m.z) (hj : j ≤ p) (n s a : ℕ) :
    shifted n s a*shifted n s (a+p) ≤ shifted n s (a+j)*shifted n s (a+(p-j)) := by
  have hf := Fibre.bare_kernel h (show 0 ≤ s+1 by omega)
  have ht := hf.translate (show a ≤ a+(p-j) by omega) (show n+1-j ≤ n+1 by omega)
  rw [show n+1-j-(a+(p-j))=n+1-(a+p) by omega,
    show n+1-j-a=n+1-(a+j) by omega] at ht
  simp only [track_at,row] at ht
  exact (mul_comm _ _).le.trans ht

theorem inside_last (hp : 1 ≤ p) (n s a : ℕ) :
    ((p:ℝ)-1)*shifted n s (a+p) ≤ inside p n s a := by
  have ht (j : ℕ) (hj : j ∈ range (p-1)) : shifted n s (a+p) ≤ shifted n s (a+j+1) := by
    have := mem_range.mp hj
    by_cases hn : a+p ≤ n
    · rw [shifted,if_pos hn,shifted,if_pos (by omega)]
      exact Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
    rw [shifted,if_neg hn]
    exact Fibre.shift_nn _ _ _
  have hh := sum_le_sum ht
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hp,Nat.cast_one] at hh
  exact hh

end WideRow

end Patterns.Weighted.AxisFlow
