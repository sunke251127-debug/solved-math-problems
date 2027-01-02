import Patterns.ScoreTwoForms

/-!
# Direction II

After removing the offset, the activity-free part and the quadratic
term can absorb the mixed term. The two long cases display the
nonnegative square that is removed before coefficient checking.
-/

noncomputable section
namespace Patterns.Weighted.ScoreTwo
open First

set_option maxHeartbeats 2500000

variable {x y z : ℝ}

theorem II_three (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 < dirII (4+x) (3+x) (2+x) (1+x) z := by
  refine lt_of_le_of_lt (show 0 ≤ (x^4+3*x^3)*(3*z-2)^2/12 by positivity) (sub_pos.mp ?_)
  unfold dirII constant line pair trip lineUp pairUp b6 b2 b3 b4 b5
  ring_nf
  positivity

theorem II_edge (hx : 0 ≤ x) (z : ℝ) :
    0 < dirII (3+x) 1 0 0 z := by
  unfold dirII constant line pair trip lineUp pairUp b6 b2 b3 b4 b5
  ring_nf
  positivity

theorem II_short (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirII (4+2*x+y) (2+x) 0 0 z := by
  unfold dirII constant line pair trip lineUp pairUp b6 b2 b3 b4 b5
  ring_nf
  positivity

theorem II_body (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirII (3+3*x+2*y) (2+2*x+y) (1+x) 0 z := by
  unfold dirII constant line pair trip lineUp pairUp b6 b2 b3 b4 b5
  ring_nf
  positivity

theorem II_tail (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirII (6+3*y+x) (4+2*y+x) (2+y+x) x z := by
  refine lt_of_le_of_lt (show 0 ≤ x^4*(3*z-2)^2/12 by positivity) (sub_pos.mp ?_)
  unfold dirII constant line pair trip lineUp pairUp b6 b2 b3 b4 b5
  ring_nf
  positivity

end Patterns.Weighted.ScoreTwo
