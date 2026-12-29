import Patterns.AxisFlowDoublePowers

/-!
# Affine super- and subsolutions

A step of size e in the power base compensates
exactly for the preceding factorial moment. The sign
of the remaining error depends only on the position
of that moment's base relative to the interval.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem double_super (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 < e)
    (hd : (A+2*B)*e=A) (hy : y-x=e) (hu : u-y=e)
    (hv : 0 ≤ v) (hx : v ≤ x) (j : ℕ) :
    A*y^(j+1)+((j:ℝ)+1)*(A*v^j)+B*x^(j+1) ≤ (A+B)*u^(j+1) := by
  have hh := double_secant_low hv (hx.trans (by linarith only [hy,he] : x ≤ y))
    (by linarith only [hu,he] : y ≤ u) j
  have hl := double_secant_low hv hx (by linarith only [hy,hu,he] : x ≤ u) j
  rw [hu] at hh
  rw [show u-x=2*e by linarith only [hy,hu]] at hl
  linear_combination A*hh + B*hl - (((j:ℝ)+1)*v^j)*hd

theorem double_sub (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 < e)
    (hd : (A+2*B)*e=A) (hy : y-x=e) (hu : u-y=e)
    (hx : 0 ≤ x) (hv : u ≤ v) (j : ℕ) :
    (A+B)*u^(j+1) ≤ A*y^(j+1)+((j:ℝ)+1)*(A*v^j)+B*x^(j+1) := by
  have hh := double_secant_high (hx.trans (by linarith only [hy,he] : x ≤ y))
    (by linarith only [hu,he] : y ≤ u) hv j
  have hl := double_secant_high hx (by linarith only [hy,hu,he] : x ≤ u) hv j
  rw [hu] at hh
  rw [show u-x=2*e by linarith only [hy,hu]] at hl
  linear_combination A*hh + B*hl + (((j:ℝ)+1)*v^j)*hd

end Patterns.Weighted.AxisFlow
