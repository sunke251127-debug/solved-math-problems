import Patterns.AxisFlowRowOrder
import Patterns.AxisFlowFibreEnds

/-!
# Unmarked rows in the support range

A shortest ordinary tile contributes a unit of delay.
The lower row therefore has a positive prefix at all the
lengths used to compare neighboring scores.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem first (m : Model Z) (s n a : ℕ) :
    row m 3 s n 1 a=shifted n s (a+1)+shifted n s (a+2)+
      shifted n s (a+3)+m.boundary*shifted n s a := by
  simp [row,sum_range_succ]

theorem advance (m : Model Z) (s n i a : ℕ) :
    row m 3 s n (i+2) a=row m 3 s n (i+1) (a+1)+row m 3 s n (i+1) (a+2)+
      row m 3 s n (i+1) (a+3)+m.z*row m 3 s n i (a+3) := by
  rw [row]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]

theorem row_pos (m : Model Z) (hn : a+i+s ≤ n) : 0 < row m 3 s n i a := by
  induction i generalizing a with
  | zero =>
    rw [row,shifted,if_pos (by omega)]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  | succ i ih =>
    have h := ih (a:=a+1) (by omega)
    cases i with
    | zero =>
      rw [first]
      rw [row] at h
      linarith only [h,Fibre.shift_nn n s (a+2),Fibre.shift_nn n s (a+3),
        mul_nonneg m.hb (Fibre.shift_nn n s a)]
    | succ j =>
      rw [advance]
      linarith only [h,Fibre.row_nn m 3 s n (j+1) (a+2),Fibre.row_nn m 3 s n (j+1) (a+3),
        mul_nonneg m.hz (Fibre.row_nn m 3 s n j (a+3))]

theorem unmarked_compare (m : Model Z) (hs : 1 ≤ s) (hi : i ≤ s)
    (hij : i ≤ j) (hj : j ≤ i+2) (hn : i+s ≤ n) :
    ((s:ℝ)+1)*plain m 3 i n (s-1)*plain m 3 j n (s+1) ≤
      (s:ℝ)*plain m 3 i n s*plain m 3 j n s := by
  have hf := Fibre.bare_kernel (Fibre.short_path (Or.inr (show 3=3 by rfl)) m.hz)
    (show i ≤ s-1+1 by omega)
  have ho := upper_order m hi hij hj
  have h : 0 < track (Weighted.bare m) 3 i s (n+1) :=
    row_pos _ (by omega : 0+i+s ≤ n)
  have ht := bare_track m hi hs
  have hr : unitPart ⊛ track (Weighted.bare m) 3 i (s-1)=track (Weighted.bare m) 3 i s := by
    rw [Fibre.raise,Nat.sub_add_cancel hs]
  rw [← hr] at ho h
  have hu := bridge hf ht ho h (Fibre.track_nn _ _ _ _ _)
  rw [hr,Fibre.raise] at hu
  exact hu

end RowNewton

end Patterns.Weighted.AxisFlow
