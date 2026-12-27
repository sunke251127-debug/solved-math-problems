import Patterns.AxisFlowSaddleRate
import Patterns.AxisFlowArcShift

/-!
# The two integer shifts cancel the same first derivative

Use opposite coefficients on the previous and next
lengths. Either choice makes the central expression
vanish at the radius together with its first derivative.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density Set

variable {P K p n k r s a b i j : ℕ} {x y z w v d t e q u g l : ℝ}

def ArcSide.orient : ArcSide → ℝ
  | .before => 1
  | .after => -1

def ArcSide.translate : ArcSide → ℝ → ℝ → ℝ
  | .before, x, y => y/x
  | .after, x, y => x/y

theorem ArcSide.translate_eq (d : ArcSide) (x y : ℝ) :
    (d.translate x y : ℂ) = d.phase x y := by
  cases d <;> simp [ArcSide.translate,ArcSide.phase]

theorem ArcSide.translate_deriv (d : ArcSide) (hx : 0 < x) :
    HasDerivAt (d.translate x) (d.orient/x) x := by
  cases d with
  | before => exact (hasDerivAt_id' x).div_const x
  | after =>
    convert (hasDerivAt_const x x).div (hasDerivAt_id' x) hx.ne' using 1
    simp only [ArcSide.orient]
    field_simp <;> ring

def saddleJet (d : ArcSide) (p : ℕ) (z x y : ℝ) :=
  saddleRate p z (saddleTilt p x) y - saddleRate p z (saddleTilt p x) x +
    d.orient*slopeMove p x (Density.share p x z)*(d.translate x y-1)

theorem saddle_jet (d : ArcSide) (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (hd : 0 < saddleLoss p x) :
    saddleJet d p z x x = 0 ∧ HasDerivAt (saddleJet d p z x) 0 x := by
  constructor
  · cases d <;> simp [saddleJet,ArcSide.translate,div_self hx.ne']
  have hh := (saddle_rate_deriv hp hx hu hz hd).sub_const (saddleRate p z (saddleTilt p x) x)
  have ht := ((d.translate_deriv hx).sub_const 1).const_mul
    (d.orient*slopeMove p x (Density.share p x z))
  convert hh.add ht using 1
  cases d <;> simp only [ArcSide.orient] <;> ring

end Patterns.Weighted.AxisFlow
