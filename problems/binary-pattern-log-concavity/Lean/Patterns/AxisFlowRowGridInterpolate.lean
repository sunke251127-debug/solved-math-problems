import Patterns.AxisFlowRowGridPolar
import Patterns.DimerProducts

/-!
# Interpolation of the spectral weight

Variation in the second factor is affine even after
convolution. The four endpoint products of two pairs
use three distinct corners.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem interval_pair (p : ℕ) (x : ℝ) :
    pair p x=(1-x/13) • pair p 0+(x/13) • pair p 13 := by
  funext i
  simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem interval_cone {us : List Grid.Corner} (hx : 0 ≤ x) (hu : x ≤ 13)
    (h0 : Cone p h h us (F ⊛ pair p 0)) (h1 : Cone p h h us (F ⊛ pair p 13)) :
    Cone p h h us (F ⊛ pair p x) := by
  rw [interval_pair p x,Length.add_right,right_scale,right_scale]
  exact (h0.scale (by linarith only [hu])).add (h1.scale (by linarith only [hx]))

theorem triple_cone (p : ℕ) (hx : 0 ≤ x) (hu : x ≤ 13) :
    Cone p 3 3 RowGrid.triple (Avoid.step p ⊛ pair p x) := by
  apply interval_cone hx hu
  · rw [show (0:ℝ)=((0:ℤ):ℝ) by simp,short_plain]
    apply Cone.base <;> first | decide | simp [RowGrid.triple,Grid.two]
  · rw [show (13:ℝ)=((13:ℤ):ℝ) by norm_num,short_plain]
    apply Cone.base <;> first | decide | simp [RowGrid.triple,Grid.two]

theorem square_cone (p : ℕ) (hx : 0 ≤ x) (hu : x ≤ 13) (hy : 0 ≤ y) (hv : y ≤ 13) :
    Cone p 4 4 RowGrid.square (pair p x ⊛ pair p y) := by
  rw [interval_pair p x,Length.add_left,scale_product,scale_product]
  apply Cone.add
  · refine Cone.scale (interval_cone hy hv ?_ ?_) (by linarith only [hu])
    all_goals
      simp only [show (0:ℝ)=((0:ℤ):ℝ) by simp,show (13:ℝ)=((13:ℤ):ℝ) by norm_num,long_plain]
      apply Cone.base <;> first | decide | norm_num [RowGrid.square]
  · refine Cone.scale (interval_cone hy hv ?_ ?_) (by linarith only [hx])
    all_goals
      simp only [show (0:ℝ)=((0:ℤ):ℝ) by simp,show (13:ℝ)=((13:ℤ):ℝ) by norm_num,long_plain]
      apply Cone.base <;> first | decide | norm_num [RowGrid.square]

end RowNewton

end Patterns.Weighted.AxisFlow
