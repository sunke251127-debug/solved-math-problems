import Patterns.FirstCover
import Patterns.FiniteAxisDifference

/-!
# Score one at arbitrary activity

The common target is the column in direction IV at p and score one.
The cleared difference has nonnegative coefficients on each length
region, with strictly positive constant term. Here n is the length
after the boundary offset and x,y,v are its truncated shifts.
-/

noncomputable section
namespace Patterns.Weighted.SingleScore
open First

def detOne (p z a b c : ℝ) := 2*(p^2+z)*b^2 - 3*p^2*a*c

def ascending (p n x y z e : ℝ) :=
  detOne p z 1 (b2 n-b2 x+e*n)
    (b4 n-2*b4 x+b4 y+z*b2 x+e*(b3 n-b3 x))

def opposite (p n x y v z : ℝ) :=
  detOne p z (n-x+1) (b3 n-2*b3 x+b3 y+z*x+(b2 n-b2 x))
    (b5 n-3*b5 x+3*b5 y-b5 v+2*z*(b3 x-b3 y)+(b4 n-2*b4 x+b4 y+z*b2 x))

set_option maxHeartbeats 2500000

variable {x y z e : ℝ}

theorem asc_short (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (he : e=0 ∨ e=1) :
    0 < ascending (1+x+y) (2+2*x+y) (1+x) 0 z e := by
  rcases he with rfl|rfl <;> unfold ascending detOne b2 b3 b4 <;> ring_nf <;> positivity

theorem asc_long (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (he : e=0 ∨ e=1) :
    0 < ascending (1+y) (2+x+2*y) (1+x+y) x z e := by
  rcases he with rfl|rfl <;> unfold ascending detOne b2 b3 b4 <;> ring_nf <;> positivity

theorem desc_three (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 < right 1 (3+x) (2+x) (1+x) z := by
  unfold right b3 b5
  ring_nf
  positivity

theorem opp_short (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < opposite (1+x+y) (2+2*x+y) (1+x) 0 0 z := by
  unfold opposite detOne b2 b3 b4 b5
  ring_nf
  positivity

theorem opp_middle (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < opposite (1+x+y) (2+3*x+2*y) (1+2*x+y) x 0 z := by
  unfold opposite detOne b2 b3 b4 b5
  ring_nf
  positivity

theorem opp_long (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < opposite (1+y) (3+x+3*y) (2+x+2*y) (1+x+y) x z := by
  unfold opposite detOne b2 b3 b4 b5
  ring_nf
  positivity

end Patterns.Weighted.SingleScore
