import Patterns.ScoreTwoForms

/-!
# Direction I from the second shift onward

Keep the two lowest offsets separate and use all four shifts on the tail.
-/

noncomputable section
namespace Patterns.Weighted.ScoreTwo
open First

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {x y z : ℝ}

theorem I_seam (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (3+y) (6+2*y) (3+y) 0 0 0 z := by
  unfold dirI adjusted lineDown pairDown tripDown line pair trip b7 b6 b2 b3 b4 b5
  ring_nf
  positivity

theorem I_unit (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (3+y) (7+2*y) (4+y) 1 0 0 z := by
  unfold dirI adjusted lineDown pairDown tripDown line pair trip b7 b6 b2 b3 b4 b5
  ring_nf
  positivity

-- Keep the long sums right-associated during normalization.
theorem I_body (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (2+x+y) (6+3*x+2*y) (4+2*x+y) (2+x) 0 0 z := by
  unfold dirI adjusted lineDown pairDown tripDown line pair trip b7 b6 b2 b3 b4 b5
  ring_nf (config := { mode := .raw })
  simp only [Mathlib.Tactic.RingNF.nnrat_rawCast,Mathlib.Tactic.RingNF.nat_rawCast_1,
    Mathlib.Tactic.RingNF.nat_rawCast_2,add_zero,pow_one]
  positivity

theorem I_late (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (1+x+y) (4+4*x+3*y) (3+3*x+2*y) (2+2*x+y) (1+x) 0 z := by
  unfold dirI adjusted lineDown pairDown tripDown line pair trip b7 b6 b2 b3 b4 b5
  ring_nf (config := { mode := .raw })
  simp only [Mathlib.Tactic.RingNF.nnrat_rawCast,Mathlib.Tactic.RingNF.nat_rawCast_1,
    Mathlib.Tactic.RingNF.nat_rawCast_2,add_zero,pow_one]
  positivity

theorem I_tail (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < dirI (2+y) (8+4*y+x) (6+3*y+x) (4+2*y+x) (2+y+x) x z := by
  unfold dirI adjusted lineDown pairDown tripDown line pair trip b7 b6 b2 b3 b4 b5
  ring_nf (config := { mode := .raw })
  simp only [Mathlib.Tactic.RingNF.nnrat_rawCast,Mathlib.Tactic.RingNF.nat_rawCast_1,
    Mathlib.Tactic.RingNF.nat_rawCast_2,add_zero,pow_one]
  positivity

end Patterns.Weighted.ScoreTwo
