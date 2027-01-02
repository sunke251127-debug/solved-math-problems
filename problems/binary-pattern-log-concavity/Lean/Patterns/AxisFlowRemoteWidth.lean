import Patterns.AxisFlowRemoteWitness
import Patterns.AxisFlowProfileFloor
import Patterns.AxisActive

/-!
# The width between the two fractional-linear iterates

The width equals the odd loss multiplied by the
lower iterate and the complement of the coordinate.
Keeping both adjacent differences also removes a
factor of two from the first-order bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

theorem remote_differences (hy : y ∈ Icc (0:ℝ) 1) (hj : 1 ≤ j) :
    (1-lower j y)*(upper j y-lower (j-1) y) = upper j y-lower j y ∧
    (1+lower j y)*(upper j y-lower (j+1) y) = upper j y-lower j y := by
  have hu := upper_pos hy j
  have hl := (lower_mem hy j).1
  constructor
  · rw [← former_step hy hj,left_difference hy,mul_div_cancel₀ _ (by positivity)]
  rw [right_difference hy,mul_div_cancel₀ _ (by positivity)]

theorem remote_width (hp : 1 ≤ P) (hz : 0 ≤ z) (ho : j%2=1) :
    let y := coord P z
    upper j y-lower j y = (1-y)*lower j y*loss j (z/(P:ℝ)^2) := by
  let y := coord P z
  have hy : y ∈ Icc (0:ℝ) 1 := coord_mem hp hz
  obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  have hh := (remote_differences hy (show 1 ≤ i+1 by omega)).1
  rw [Nat.add_sub_cancel] at hh
  have he : (1+lower i y)*lower (i+1) y = y+lower i y := by
    have ha := (lower_mem hy i).1
    rw [lower,Axis.step,mul_div_cancel₀ _ (by positivity)]
  have hl : (1-lower (i+1) y)*(y+lower i y) = (1-y)*lower (i+1) y := by
    linarith only [he]
  have hd : upper (i+1) y-lower i y=(y+lower i y)*loss (i+1) (z/(P:ℝ)^2) :=
    left_loss hp hz i (by omega)
  dsimp only
  rw [← hh,hd,← mul_assoc,hl]

theorem remote_width_cap (hy : y ∈ Icc (0:ℝ) 1) (hj : 1 ≤ j)
    (ha : 0 ≤ profile P j y) :
    (j:ℝ)^2*(upper j y-lower j y) ≤ (P:ℝ)+1+upper j y := by
  obtain ⟨hx,hu⟩ := remote_differences hy hj
  have hl := lower_rises hy (j-1)
  rw [Nat.sub_add_cancel hj] at hl
  have hs : 2*(upper j y-lower j y) ≤ upper j y-lower (j-1) y+(upper j y-lower (j+1) y) := by
    linarith only [hx,hu,mul_le_mul_of_nonneg_left (hl.trans (lower_rises hy j)) (lower_mem hy j).1]
  unfold profile at ha
  have ht := sub_nonneg.mpr (above_next hy j)
  linarith only [ha,mul_le_mul_of_nonneg_left hs (sq_nonneg (j:ℝ)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) ht,ht]

end Patterns.Weighted.AxisFlow
