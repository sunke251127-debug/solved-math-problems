import Patterns.ScoreTwoForms

/-!
# Direction III

The two bounded regions meet at twice the pattern parameter. The
shift by one past this boundary is handled separately.
-/

noncomputable section
namespace Patterns.Weighted.ScoreTwo
open First

set_option maxHeartbeats 2500000

variable {x y z : ℝ}

theorem III_three (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 < dirIII (5+x) (4+x) (3+x) (2+x) z := by
  unfold dirIII constant line pair trip b6 b2 b4 b5
  ring_nf
  positivity

theorem III_short (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirIII (4+2*x+y) (2+x) 0 0 z := by
  unfold dirIII constant line pair trip b6 b2 b4 b5
  ring_nf
  positivity

theorem III_unit (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirIII (7+2*y) (4+y) 1 0 z := by
  unfold dirIII constant line pair trip b6 b2 b4 b5
  ring_nf
  positivity

theorem III_body (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirIII (6+3*x+2*y) (4+2*x+y) (2+x) 0 z := by
  unfold dirIII constant line pair trip b6 b2 b4 b5
  ring_nf
  positivity

theorem III_tail (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirIII (6+3*y+x) (4+2*y+x) (2+y+x) x z := by
  unfold dirIII constant line pair trip b6 b2 b4 b5
  ring_nf
  positivity

end Patterns.Weighted.ScoreTwo
