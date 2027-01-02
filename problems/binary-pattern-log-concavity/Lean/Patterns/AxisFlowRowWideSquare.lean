import Patterns.AxisFlowRowWide

/-!
# A quadratic lower bound for the interior sum

Retain the dependence on the actual width. The bound
involves only the number of interior offsets and the
two endpoint coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer RowNewton

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WideRow

theorem pair_mean (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ z) (h : z ≤ x*y) :
    2*Real.sqrt z ≤ x+y := by
  have hs := Real.sq_sqrt hc
  apply le_of_sq_le_sq _ (add_nonneg hx hy)
  linarith only [hs,h,sq_nonneg (x-y)]

theorem inside_square (m : Model Z) (hh : Fibre.SmoothPath p m.z) (hp : 1 ≤ p)
    (n s a : ℕ) : ((p:ℝ)-1)^2*(shifted n s a*shifted n s (a+p)) ≤ inside p n s a^2 := by
  let f (j : ℕ) := shifted n s (a+j+1)
  let z := shifted n s a*shifted n s (a+p)
  have hz : 0 ≤ z := mul_nonneg (Fibre.shift_nn _ _ _) (Fibre.shift_nn _ _ _)
  have ht (j : ℕ) (hj : j ∈ range (p-1)) :
      2*Real.sqrt z ≤ f j+f (p-1-1-j) := by
    have := mem_range.mp hj
    apply pair_mean (Fibre.shift_nn _ _ _) (Fibre.shift_nn _ _ _) hz
    have hl := reflected m hh (show j+1 ≤ p by omega) n s a
    rw [← Nat.add_assoc,show a+(p-(j+1))=a+(p-1-1-j)+1 by omega] at hl
    exact hl
  have hu := sum_le_sum ht
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hp,Nat.cast_one,
    sum_add_distrib,sum_range_reflect f (p-1)] at hu
  have hs : ((p:ℝ)-1)*Real.sqrt z ≤ inside p n s a := by
    change _ ≤ ∑ j ∈ range (p-1), f j
    linarith only [hu]
  have ha : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hb := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr ha) (Real.sqrt_nonneg z)) hs 2
  rw [mul_pow,Real.sq_sqrt hz] at hb
  exact hb

end WideRow

end Patterns.Weighted.AxisFlow
