import Patterns.AxisFlowPivotPaceDiagonal

/-!
# The diagonal product at a fixed total residual length

Use the mean residual length to control the product of the two
diagonal bounds. The rational estimate does not depend on the split of
that length between the rows.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_pace_four (s : ℕ) :
    fivePace s^4 ≤ 1+3/(2*((s:ℝ)+1)) := by
  unfold fivePace
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem drop_product_length (hx : 0 ≤ X) (hy : 0 ≤ Y) (ht : X+Y ≤ 2*L) :
    X*Y/((X+4)*(Y+4)) ≤ L^2/(L+4)^2 := by
  have hl : 0 ≤ L := by linarith
  have hh : X*Y ≤ L^2 := by
    linarith only [sq_nonneg (X-Y),
      pow_le_pow_left₀ (add_nonneg hx hy) ht 2]
  have hm : 2*X*Y ≤ (X+Y)*L := by
    linarith only [sq_nonneg (X-Y),mul_le_mul_of_nonneg_left ht (add_nonneg hx hy)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_right hm hl]

theorem drop_length_floor (hl : 0 ≤ L) :
    L^2/(L+4)^2 ≤ 1-8/(L+8) := by
  field_simp
  linarith only [hl]

theorem five_drop_product (ht : (t:ℝ)+v ≤ 2*L) (s : ℕ) :
    fiveDrop s t*fiveDrop s v ≤ 1-8/(L+8)+3/(2*((s:ℝ)+1)) := by
  have hl : 0 ≤ L := by
    linarith only [ht,Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) v]
  have hx := drop_product_length (Nat.cast_nonneg (α:=ℝ) t)
    (Nat.cast_nonneg (α:=ℝ) v) ht
  have hu := (hx.trans (drop_length_floor hl)).trans (sub_le_self _ (by positivity))
  rw [fiveDrop,fiveDrop,div_mul_div_comm,
    show fivePace s^2*t*(fivePace s^2*v) = fivePace s^4*((t:ℝ)*v) by ring,
    mul_div_assoc]
  linarith only [hx,drop_length_floor hl,
    mul_le_mul_of_nonneg_right (five_pace_four s)
      (show 0 ≤ ((t:ℝ)*v)/((t+4)*(v+4)) by positivity),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 3/(2*((s:ℝ)+1)) by positivity)]

end Patterns.Weighted.AxisFlow
