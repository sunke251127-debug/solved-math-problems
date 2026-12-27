import Patterns.AxisBandObstruction
import Patterns.ScoreThreeWindow

/-!
# Score restrictions on both ends of a failed interval

The cap is available at a column contact, including when
another column fails there. Thus the small-score exclusion
applies to resized centers as well.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis LocalAxis

variable {P K J : ℕ} {s : Side} {z v w : ℝ} {c : Center}

theorem Point.four (h : Point P K s z c) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    4 ≤ c.k :=
  ScoreThree.four_le hp hk h.1 h.2.2.1.1 h.2.2.1.2.1 h.2.2.1.2.2.le

theorem Edge.four (h : Edge P K J s z c) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hj : firstOddAtLeast K ≤ J) : 4 ≤ c.k :=
  (h.point hp hk hj).four hp hk

theorem Hole.four (h : Hole P K v w c) (hp : 1 ≤ P) (hk : 1 ≤ K) : 4 ≤ c.k :=
  h.2.1.four hp hk

end Patterns.Weighted.AxisBand
