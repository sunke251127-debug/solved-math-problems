import Patterns.ScoreTwoForms

/-!
# Direction I up to the second shift

For the first band split the two distances at their diagonal.
The odd branch is used throughout.
-/

noncomputable section
namespace Patterns.Weighted.ScoreTwo
open First

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {x y z : ℝ}

theorem I_three (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 < dirI 1 (5+x) (4+x) (3+x) (2+x) (1+x) z := by
  unfold dirI adjusted lineDown pairDown tripDown line pair trip b7 b6 b2 b3 b4 b5
  ring_nf
  positivity

theorem I_edge (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (5+y) (6+y) 1 0 0 0 z := by
  unfold dirI adjusted lineDown pairDown tripDown line pair trip b7 b6 b2 b3 b4 b5
  ring_nf
  positivity

-- Keep the long sums right-associated during normalization.
theorem I_near (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (3+x+2*y) (5+2*x+3*y) (2+x+y) 0 0 0 z := by
  unfold dirI adjusted lineDown pairDown tripDown line pair trip b7 b6 b2 b3 b4 b5
  ring_nf (config := { mode := .raw })
  simp only [Mathlib.Tactic.RingNF.nnrat_rawCast,Mathlib.Tactic.RingNF.nat_rawCast_1,
    Mathlib.Tactic.RingNF.nat_rawCast_2,add_zero,pow_one]
  positivity

theorem I_deep (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (3+2*x+y) (5+3*x+y) (2+x) 0 0 0 z := by
  unfold dirI adjusted lineDown pairDown tripDown line pair trip b7 b6 b2 b3 b4 b5
  ring_nf (config := { mode := .raw })
  simp only [Mathlib.Tactic.RingNF.nnrat_rawCast,Mathlib.Tactic.RingNF.nat_rawCast_1,
    Mathlib.Tactic.RingNF.nat_rawCast_2,add_zero,pow_one]
  positivity

end Patterns.Weighted.ScoreTwo
