import Patterns.AxisFlowThinGaussian

/-!
# A common majorant for the small angular window

The leading and companion errors use the same
polynomial envelope. The mass of the Gaussian is
kept in the bound for the companion.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Switch AxisPressure Low

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def thinAmp (e u : ℝ) := 1001/1000*bellHeight e*(bellModel u+bellMajor u/400000)

def thinError (g y e u : ℝ) := (1+g)/400000*bellMajor u+y*thinAmp e u

theorem thin_envelope (hu : 0 ≤ u) (hx : 0 ≤ x) (hv : x ≤ u/400000) :
    (9*u^2+1)*x*bellWeight u ≤ bellMajor u/400000 := by
  have hw := (bell_weight u).1.trans_le (bell_weight u).2
  have hh : 9*u^2+1 ≤ bellPoly u := by
    rw [bellPoly]
    linarith only [sq_nonneg u,show 0 ≤ u^4 by positivity]
  rw [bellMajor]
  have hp := (by unfold bellPoly; positivity : 0 ≤ bellPoly u)
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul hh hv hx hp) hw.le]

theorem thin_gaussian_error (hg : 0 ≤ g) (hv : x ≤ u/400000) :
    bellError u x g ≤ (1+g)/400000*bellMajor u := by
  have hw := (bell_weight u).1.trans_le (bell_weight u).2
  have hp : 0 ≤ bellPoly u := by unfold bellPoly; positivity
  unfold bellMajor bellError
  linarith only [mul_le_mul_of_nonneg_left hv
    (show 0 ≤ bellPoly u*(1+g)*bellWeight u by positivity)]

theorem thin_project (ha : ‖A-(v:ℂ)‖ ≤ bellError u x g)
    (hb : ‖B‖ ≤ y*thinAmp e u) (hg : 0 ≤ g) (hv : x ≤ u/400000) :
    |(A+B).re-v| ≤ thinError g y e u := by
  have hh := Complex.abs_re_le_norm (A+B-(v:ℂ))
  rw [Complex.sub_re,Complex.ofReal_re] at hh
  apply hh.trans
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add (ha.trans (thin_gaussian_error hg hv)) hb)

end Patterns.Weighted.AxisFlow
