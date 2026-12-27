import Patterns.AxisFlowSaddleWeight

/-!
# Marking in a direction of constant monomer fraction

The coefficient of the length mark is frozen at x.
The derivative at this point loses the entire variance
term caused by switching between the two tile types.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density Set

variable {P K p n k r s a b i j : ℕ} {x y z w v d t e q u g l : ℝ}

def saddleTilt (p : ℕ) (x : ℝ) := -1/(2*saddleLoss p x)

def saddleRate (p : ℕ) (z t y : ℝ) :=
  (1-Density.share p y z)/2+t*AxisPressure.speed p z y

theorem saddle_rate (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (t : ℝ) :
    saddleRate p z t x =
      Density.euler (fun w => Density.pressure p w x) z+t*Density.euler (Density.pressure p z) x := by
  rw [pressure_weight hp hx hu hz,Density.slope_eq hp hx hu hz]
  rfl

theorem saddle_tilt (hd : 0 < saddleLoss p x) :
    saddleTilt p x * (2*saddleLoss p x) = -1 :=
  div_mul_cancel₀ _ (by positivity)

theorem saddle_level (hd : 0 < saddleLoss p x) (z : ℝ) :
    saddleRate p z (saddleTilt p x) x =
      saddleTilt p x*(2+Density.geom x+Density.mean p x) := by
  unfold saddleRate AxisPressure.speed Density.slope
  have he := saddle_tilt hd
  unfold saddleLoss at he
  linarith only [he,congrArg (fun t => t*Density.share p x z) he]

theorem saddle_rate_deriv (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (hd : 0 < saddleLoss p x) :
    HasDerivAt (saddleRate p z (saddleTilt p x))
      (-slopeMove p x (Density.share p x z)/x) x := by
  have h := (((hasDerivAt_const x (1:ℝ)).sub (Density.share_deriv hp hx hu hz)).div_const 2).add
    ((Density.slope_deriv hp hx hu hz).const_mul (saddleTilt p x))
  convert h using 1
  rw [saddle_spread,show Density.mean p x-Density.cost p = -saddleLoss p x by unfold saddleLoss; ring]
  unfold slopeMove saddleTilt
  field_simp
  ring

theorem slope_move_pos (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (hd : 0 < saddleLoss p x) : 0 < slopeMove p x (Density.share p x z) :=
  div_pos (fixed_spread_pos hp hx hu (Density.share_bounds hp hx hu hz).1) (by positivity)

end Patterns.Weighted.AxisFlow
