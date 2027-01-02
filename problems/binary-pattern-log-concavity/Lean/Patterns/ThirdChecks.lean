import Patterns.ThirdPositive

/-!
# The four tests in both IV columns

The kernel computes the coefficients from the integer binomial
rows. No list of precomputed coefficients is imported.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Track
open Adjacent CoefficientBox

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {d : Track} {x z t : ℝ}

theorem delta_rest (hd : d.base = true) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 < d.delta x z - d.leading x*z^5 := by
  refine rest_sound hd ?_ hx hz
  cases d <;> first | contradiction | decide +kernel

theorem delta_upper (hd : d.base = true) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    d.delta x (1+t) ≤ (d.delta x 1 + t*d.leading x)*(1+t)^4 := by
  refine upper_sound hd ?_ hx ht
  cases d <;> first | contradiction | decide +kernel

theorem delta_move (hd : d.base = true) (hx : 0 ≤ x) (hz : 1 ≤ z) :
    0 < d.delta (x+1) z*d.leading x - d.delta x z*d.leading (x+1) := by
  refine move_sound hd ?_ hx hz
  cases d <;> first | contradiction | decide +kernel

theorem delta_scaled (hd : d.base = true) (hx : 0 ≤ x) (hz : 0 < z) (ht : 0 < t) :
    0 < d.delta x z*(z+t)^5 - d.delta x (z+t)*z^5 := by
  refine scaled_sound hd ?_ hx hz ht
  cases d <;> first | contradiction | decide +kernel

end Patterns.Weighted.ScoreThree.Track
