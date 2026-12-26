import Patterns.ScoreThreeTrack

/-!
# A single sign change in the three exceptional columns

The leading term can have either sign. All other coefficients
are nonnegative polynomials in the excess length, with positive
constant term. Scaling by the fifth power gives a strict comparison.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree.Track
open First ScoreTwo
open Patterns.Weighted.ScoreThree

variable (d : Track) {x z t : ℝ}

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem remainder (hx : 0 ≤ x) (hz : 0 ≤ z) : 0 < d.poly x z - d.lead x*z^5 := by
  cases d <;> simp only [poly,lead,dirIII,dirIV,difference,pair,trip,quart,
    pairUp,tripUp,quartUp,b9,b8,b7,b6,b5,b4,b3,b2] <;> ring_nf <;> positivity

/-- After division by z⁵ the polynomial is strictly decreasing on z > 0. -/
theorem scaled (hx : 0 ≤ x) (hz : 0 < z) (ht : 0 < t) :
    0 < d.poly x z*(z+t)^5 - d.poly x (z+t)*z^5 := by
  cases d <;> simp only [poly,dirIII,dirIV,difference,pair,trip,quart,
    pairUp,tripUp,quartUp,b9,b8,b7,b6,b5,b4,b3,b2] <;> ring_nf <;> positivity

/-- A bound on the lower powers for z = 1+t. -/
theorem estimate (hx : 0 ≤ x) (ht : 0 ≤ t) :
    d.poly x (1+t) ≤ (d.poly x 1 + t*d.lead x)*(1+t)^4 := by
  apply sub_nonneg.mp
  cases d <;> simp only [poly,lead,dirIII,dirIV,difference,pair,trip,quart,
    pairUp,tripUp,quartUp,b9,b8,b7,b6,b5,b4,b3,b2] <;> ring_nf <;> positivity

end Patterns.Weighted.ScoreThree.Track
