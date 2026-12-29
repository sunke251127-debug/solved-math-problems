import Patterns.AxisFlowDoubleCorrection

/-!
# Two secant estimates for natural powers

A reference point outside the interval bounds all
the intermediate monomials in the difference of
powers. The estimates include exponent one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem double_secant_low (hv : 0 ≤ v) (hx : v ≤ x) (hy : x ≤ y) (j : ℕ) :
    ((j:ℝ)+1)*(y-x)*v^j ≤ y^(j+1)-x^(j+1) := by
  have hn := hv.trans hx
  induction j with
  | zero => simp
  | succ j ih =>
    have ha := mul_le_mul ih (hx.trans hy)
      hv (sub_nonneg.mpr (pow_le_pow_left₀ hn hy _))
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hx (j+1))
      (sub_nonneg.mpr hy)
    rw [Nat.cast_succ]
    linear_combination ha + hb

theorem double_secant_high (hx : 0 ≤ x) (hy : x ≤ y) (hv : y ≤ v) (j : ℕ) :
    y^(j+1)-x^(j+1) ≤ ((j:ℝ)+1)*(y-x)*v^j := by
  have hn := hx.trans hy
  induction j with
  | zero => simp
  | succ j ih =>
    have hp := sub_nonneg.mpr (pow_le_pow_left₀ hx hy (j+1))
    have ha := mul_le_mul ih hv hn (hp.trans ih)
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (hy.trans hv) (j+1))
      (sub_nonneg.mpr hy)
    rw [Nat.cast_succ]
    linear_combination ha + hb

end Patterns.Weighted.AxisFlow
