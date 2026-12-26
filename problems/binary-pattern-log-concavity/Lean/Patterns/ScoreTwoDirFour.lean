import Patterns.ScoreTwoForms

/-!
# Direction IV

The degree shift increases the support threshold by one. The lowest
possible shifts have their own one-variable formulas.
-/

noncomputable section
namespace Patterns.Weighted.ScoreTwo
open First

set_option maxHeartbeats 2500000

variable {x y z : ℝ}

theorem IV_three (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 < dirIV (6+x) (5+x) (4+x) (3+x) z := by
  unfold dirIV constant lineUp pairUp tripUp b7 b6 b3 b5
  ring_nf
  positivity

theorem IV_edge (hy : 0 ≤ y) (z : ℝ) :
    0 < dirIV (7+y) 2 0 0 z := by
  unfold dirIV constant lineUp pairUp tripUp b7 b6 b3 b5
  ring_nf
  positivity

theorem IV_short (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirIV (6+2*x+y) (3+x) 0 0 z := by
  unfold dirIV constant lineUp pairUp tripUp b7 b6 b3 b5
  ring_nf
  positivity

theorem IV_unit (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirIV (7+2*y) (4+y) 1 0 z := by
  unfold dirIV constant lineUp pairUp tripUp b7 b6 b3 b5
  ring_nf
  positivity

theorem IV_body (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirIV (6+3*x+2*y) (4+2*x+y) (2+x) 0 z := by
  unfold dirIV constant lineUp pairUp tripUp b7 b6 b3 b5
  ring_nf
  positivity

theorem IV_tail (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirIV (6+3*y+x) (4+2*y+x) (2+y+x) x z := by
  unfold dirIV constant lineUp pairUp tripUp b7 b6 b3 b5
  ring_nf
  positivity

end Patterns.Weighted.ScoreTwo
