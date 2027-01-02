import Patterns.AxisFlowRowLiteral

/-!
# Restoring the boundary in the width-three comparison

The first-edge correction contributes four unmarked
products. Their slot counts differ by zero, one or two.
Each therefore satisfies the same factorial estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

def value (m : Model Z) (n r s : ℕ) := row m 3 s n r 0

theorem unpack (m : Model Z) (n s : ℕ) (hr : 1 ≤ r) :
    value m n r s=plain m 3 r n s+m.boundary*plain m 3 (r-1) n s := by
  rw [value,row_decomp,if_neg (by omega)]

theorem lower_compare (m : Model Z) (hs : 1 ≤ s) (hr : 2 ≤ r)
    (hl : r ≤ s+1) (hn : r-1+s ≤ n) :
    ((s:ℝ)+1)*value m n (r-1) (s-1)*value m n r (s+1) ≤
      (s:ℝ)*value m n (r-1) s*value m n r s := by
  have ha := unmarked_compare m hs (show r-1 ≤ s by omega)
    (show r-1 ≤ r by omega) (by omega) hn
  have hb := unmarked_compare m hs (show r-1 ≤ s by omega) le_rfl (by omega) hn
  have hc := unmarked_compare m hs (show r-1-1 ≤ s by omega)
    (show r-1-1 ≤ r by omega) (by omega) (show r-1-1+s ≤ n by omega)
  have hd := unmarked_compare m hs (show r-1-1 ≤ s by omega)
    (show r-1-1 ≤ r-1 by omega) (by omega) (show r-1-1+s ≤ n by omega)
  rw [unpack m _ _ (show 1 ≤ r-1 by omega),unpack m _ _ (show 1 ≤ r by omega),
    unpack m _ _ (show 1 ≤ r-1 by omega),unpack m _ _ (show 1 ≤ r by omega)]
  linarith only [ha,mul_le_mul_of_nonneg_left hb m.hb,mul_le_mul_of_nonneg_left hc m.hb,
    mul_le_mul_of_nonneg_left hd (sq_nonneg m.boundary)]

theorem diagonal (hs : 1 ≤ s) (hr : 2 ≤ r)
    (hl : r ≤ s+1) (hn : r-1+s ≤ n) (hb : 0 < value m n r s) :
    ((s:ℝ)+1)*(value m n (r-1) (s-1)*value m n (r+1) (s+1)) ≤
      (s:ℝ)*(value m n (r-1) s*value m n (r+1) s) := by
  have hx := lower_compare m hs hr hl hn
  have hy := Fibre.forward (Fibre.short_path (Or.inr (show 3=3 by rfl)) m.hz) hl n
  apply le_of_mul_le_mul_right _ hb
  unfold value at *
  linarith only [mul_le_mul_of_nonneg_right hx (Fibre.row_nn m 3 s n (r+1) 0),
    mul_le_mul_of_nonneg_left hy
      (mul_nonneg (by positivity : 0 ≤ (s:ℝ)+1) (Fibre.row_nn m 3 (s-1) n (r-1) 0))]

end RowNewton

end Patterns.Weighted.AxisFlow
