import Patterns.AxisFlowSaddleLoss

/-!
# Weight derivatives at a positive radius

The two characteristic roots have a half-gap factor.
For the positive root the logarithmic derivative with
respect to weight is half the uncovered fraction.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density Set

variable {P K p n k r s a b i j : ℕ} {x y z w v d t e q u g l : ℝ}

theorem saddle_identity (p : ℕ) (hx : 0 < x) (hz : 0 < z) :
    Density.gap p z x ^ 2 - Density.words p x ^ 2 = 4*z*x^p := by
  unfold Density.gap
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem gap_weight (p : ℕ) (hx : 0 < x) (hz : 0 < z) :
    HasDerivAt (fun w => Density.gap p w x) (2*x^p/Density.gap p z x) z := by
  have h := ((hasDerivAt_const z (Density.words p x ^ 2)).add
    (((hasDerivAt_id' z).const_mul 4).mul_const (x^p))).sqrt
      (show Density.words p x ^ 2 + 4*z*x^p ≠ 0 by positivity)
  convert h using 1
  change 2*x^p/Density.gap p z x = _/(2*Density.gap p z x)
  have hg : 0 < Density.gap p z x := Density.gap_pos hx hz
  field_simp <;> ring

theorem root_weight (p : ℕ) (hx : 0 < x) (hz : 0 < z) :
    HasDerivAt (fun w => Density.root p w x)
      ((1-Density.share p x z)/2 * Density.root p z x / z) z := by
  have hg : 0 < Density.gap p z x := Density.gap_pos hx hz
  have h := ((gap_weight p hx hz).const_add (Density.words p x)).div_const 2
  convert h using 1
  rw [show Density.share p x z = Density.words p x/Density.gap p z x from rfl]
  unfold Density.root
  field_simp
  linarith only [saddle_identity p hx hz]

theorem base_weight (p : ℕ) (hx : 0 < x) (hz : 0 < z) :
    HasDerivAt (fun w => Density.base p w x)
      ((1-Density.share p x z)/2 * Density.base p z x / z) z := by
  convert (root_weight p hx hz).const_mul (Density.geom x) using 1
  unfold Density.base
  ring

theorem pressure_weight (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    Density.euler (fun w => Density.pressure p w x) z = (1-Density.share p x z)/2 := by
  have h := ((base_weight p hx hz).log (Density.base_pos hp hx hu hz).ne').deriv
  unfold Density.euler Density.pressure
  rw [h]
  have hb := Density.base_pos hp hx hu hz
  field_simp

end Patterns.Weighted.AxisFlow
