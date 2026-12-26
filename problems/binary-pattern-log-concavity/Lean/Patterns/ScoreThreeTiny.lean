import Patterns.ScoreThreeForms
import Patterns.ScoreThreeProfile

/-!
# Direct sign proofs for the two smallest parameters

Set x equal to the excess length above the support minimum.
In direction IV, separate the leading term, whose coefficient
contains the quartic. The remaining terms are positive even at
the endpoint. The comparison for p = 2 and P = 1 needs no cap.
-/

noncomputable section
namespace Patterns.Weighted.ScoreThree
open First ScoreTwo

set_option maxHeartbeats 1500000

variable {x z : ℝ}

theorem I_one (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 < dirI 1 (6+x) (5+x) (4+x) (3+x) (2+x) (1+x) z := by
  unfold dirI difference pairDown tripDown quartDown pair trip quart b9 b8 b7 b6 b2 b3 b4 b5
  ring_nf
  positivity

theorem II_one (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 < dirII 1 (6+x) (5+x) (4+x) (3+x) (2+x) z := by
  unfold dirII difference pair trip quart lineUp pairUp tripUp b8 b7 b6 b2 b3 b4 b5
  ring_nf
  positivity

theorem III_one (hx : 0 ≤ x) (hz : 0 ≤ z) (hc : 0 ≤ small z) :
    0 < dirIII 1 (6+x) (5+x) (4+x) (3+x) (2+x) z := by
  have ht := sub_nonneg.mpr (small_bound hz hc)
  refine lt_of_le_of_lt
    (show 0 ≤ (9/2-z)*z^4*(47*x^4+219*x^3)/36 by positivity) (sub_pos.mp ?_)
  unfold dirIII difference pair trip quart b8 b7 b6 b2 b4 b5
  ring_nf
  positivity

theorem IV_one (hx : 0 ≤ x) (hz : 0 ≤ z) (hc : 0 ≤ small z) :
    0 < dirIV 1 (7+x) (6+x) (5+x) (4+x) (3+x) z := by
  have ht := sub_nonneg.mpr (small_bound hz hc)
  refine lt_of_le_of_lt (show 0 ≤ (2*z+1)*small z*x^7/144 +
    (9/2-z)*(z^4*(46*x^6+434*x^5+2146*x^4+5852*x^3+8320*x^2+4800*x) +
      z^3*(82*x^6+410*x^5))/36 by positivity) (sub_pos.mp ?_)
  unfold dirIV difference pairUp tripUp quartUp b9 b8 b7 b6 b3 b5 small
  ring_nf
  positivity

theorem IV_two (hx : 0 ≤ x) (hz : 0 ≤ z) (hc : 0 ≤ double z) :
    0 < dirIV 2 (9+x) (7+x) (5+x) (3+x) (1+x) z := by
  have ht := sub_nonneg.mpr (double_bound hz hc)
  refine lt_of_le_of_lt (show 0 ≤ (z+2)*double z*x^7/9 +
    (50-z)*z^4*(64*x^6+136*x^5)/36 by positivity) (sub_pos.mp ?_)
  unfold dirIV difference pairUp tripUp quartUp b9 b8 b7 b6 b3 b5 double
  ring_nf
  positivity

theorem IV_two_lower (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 < dirIV 1 (9+x) (7+x) (5+x) (3+x) (1+x) z := by
  unfold dirIV difference pairUp tripUp quartUp b9 b8 b7 b6 b3 b5
  ring_nf
  positivity

end Patterns.Weighted.ScoreThree
