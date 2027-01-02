import Patterns.AxisFlowPathGridFive

/-!
# Interpolating by the sum and the product

For x+y ≤ 2u, the product is bounded by u(x+y)/2. These two relations make all three interpolation coefficients nonnegative.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length Avoid Dimer PathSpectrum RowNewton

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve
variable {e : Bool} {c : Center}

namespace PathLine

theorem interpolate (p : ℕ) (x y : ℝ) (hd : 0 < u) :
    pair p x ⊛ pair p y =
      (1-(x+y)/(2*u)) • (pair p 0 ⊛ pair p 0)+
      ((x+y)/(2*u)-x*y/u^2) • (pair p (2*u) ⊛ pair p 0)+
      (x*y/u^2) • (pair p u ⊛ pair p u) := by
  simp only [pair,Length.add_left,Length.add_right,scale_product,right_scale,
    Length.comm (domino p) (Avoid.step p ⊛ Avoid.step p)]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem envelope {d : ℤ} (hd : 0 < d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x+y ≤ 2*(d:ℝ)) :
    Cone p 4 4 (PathGrid.triangle d) (pair p x ⊛ pair p y) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hh : 0 ≤ (x+y)/(2*d)-x*y/(d:ℝ)^2 := by
    field_simp
    linarith only [sq_nonneg (x-y),mul_le_mul_of_nonneg_right hu (add_nonneg hx hy)]
  rw [interpolate p x y hd']
  refine Cone.add (Cone.add (Cone.scale ?_ (sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr hu))) (Cone.scale ?_ hh)) (Cone.scale ?_ (by positivity))
  · rw [show (0:ℝ)=((0:ℤ):ℝ) by simp,long_plain]
    exact Cone.base (by simp [PathGrid.triangle]) le_rfl (by norm_num) le_rfl (by norm_num)
  · rw [show 2*(d:ℝ)=((2*d:ℤ):ℝ) by simp,
      show (0:ℝ)=((0:ℤ):ℝ) by simp,long_plain]
    exact Cone.base (by simp [PathGrid.triangle]) le_rfl (add_nonneg (mul_nonneg (by decide : (0:ℤ) ≤ 2) hd.le) le_rfl) le_rfl (by norm_num)
  rw [long_plain]
  exact Cone.base (by simp [PathGrid.triangle,two_mul]) le_rfl (add_nonneg hd.le hd.le) le_rfl
    (mul_nonneg hd.le hd.le)

end PathLine

end Patterns.Weighted.AxisFlow
