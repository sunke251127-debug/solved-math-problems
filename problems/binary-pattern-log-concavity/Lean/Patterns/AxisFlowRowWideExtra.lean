import Patterns.AxisFlowRowWideTerms

/-!
# A second source of ordinary tiles at even scores

Keep the first summand in the recurrence for an even
index. Its remaining odd row offers at least p−1 lengths
before the last shift. This estimate uses no boundary.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer RowNewton

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WideRow

theorem span_last (hp : 1 ≤ p) (n s a : ℕ) :
    ((p:ℝ)-1)*shifted n s (a+p) ≤ spanSum p n s (a+1) := by
  have ht (j : ℕ) (hj : j ∈ range (p-1)) :
      shifted n s (a+p) ≤ shifted n s (a+1+j+1) := by
    have := mem_range.mp hj
    by_cases hn : a+p ≤ n
    · rw [shifted,if_pos hn,shifted,if_pos (by omega)]
      exact Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
    rw [shifted,if_neg hn]
    exact Fibre.shift_nn _ _ _
  have hh := sum_le_sum ht
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hp,Nat.cast_one] at hh
  rw [span_split hp]
  exact hh.trans (le_add_of_nonneg_right (Fibre.shift_nn _ _ _))

theorem first_ordinary (m : Model Z) (hp : 1 ≤ p) (n s i : ℕ) :
    m.z^i*((i:ℝ)+1)*(((p:ℝ)-1)*shifted n s (p*i+p)) ≤ row m p s n (2*i+2) 0 := by
  have ht := ordinary m p s n i 1
  rw [show 1+p*i=p*i+1 by omega] at ht
  have hz := m.hz
  apply le_trans (mul_le_mul_of_nonneg_left (span_last hp n s (p*i)) (by positivity))
  apply ht.trans
  rw [row]
  apply le_add_of_le_of_nonneg _ (mul_nonneg hz (Fibre.row_nn _ _ _ _ _ _))
  exact single_le_sum (f:=fun j => row m p s n (2*i+1) (0+j+1))
    (fun _ _ => Fibre.row_nn _ _ _ _ _ _) (mem_range.mpr (show 0 < p by omega))

theorem boundary_terms (he : m.boundary=1) (hp : 1 ≤ p) (n s i : ℕ) :
    m.z^i*((i:ℝ)+1)*(inside p n s (p*i)+(p:ℝ)*shifted n s (p*i+p)) ≤
      entryAt m p n (2*i+2) s := by
  have ha := first_ordinary (Weighted.bare m) hp n s i
  have hb := ordinary (Weighted.bare m) p s n i 0
  simp only [zero_add,show (Weighted.bare m).z=m.z by rfl] at ha hb
  rw [span_split hp] at hb
  rw [expand_row m p _ _ (by omega),he,one_mul,show 2*i+2-1=2*i+1 by omega]
  unfold plain
  linarith only [ha,hb]

end WideRow

end Patterns.Weighted.AxisFlow
