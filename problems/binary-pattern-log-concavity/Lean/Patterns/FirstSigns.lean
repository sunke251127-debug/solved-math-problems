import Patterns.FirstLayers

/-! Exact sign checks for the first score. x, y and v stand for the
nonnegative parts of N-p, N-2p and N-3p. -/

noncomputable section
namespace Patterns.Weighted.First

def left (p n x y v z : ℝ) :=
  (p^3+p^2+2*p*z+z) * (b3 n-2*b3 x+b3 y+z*x+(b2 n-b2 x))^2 -
  2*(p^2+p+z)^2 *
    (b5 n-3*b5 x+3*b5 y-b5 v+2*z*(b3 x-b3 y)+(b4 n-2*b4 x+b4 y+z*b2 x))

def small (p n z : ℝ) :=
  (p+1)*(p^3+p^2+2*p*z+z) * (b3 n+b2 n)^2 -
  2*(p^2+p+z)^2 * (n+1) * (b5 n+b4 n)

def middle (p n x y z e : ℝ) :=
  (p^2+p*e+z)*(b2 n-b2 x+e*n)^2 -
  2*(p+e)^2*(b4 n-2*b4 x+b4 y+z*b2 x+e*(b3 n-b3 x))

def right (p n x y z : ℝ) :=
  2*(p^2+z)*(b3 n-b3 x)^2 - 3*p^2*n*(b5 n-2*b5 x+b5 y+z*b3 x)

set_option maxHeartbeats 6000000

theorem up_short (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    0 < small (x+y+2) (x+2) z := by
  have h : 0 ≤ (x^3/6+x^4/3+2*x^5/15+x^6/60) * (1-z^2) := mul_nonneg (by positivity) (by nlinarith)
  refine lt_of_le_of_lt h ?_
  rw [← sub_pos]
  unfold small b2 b3 b4 b5
  ring_nf
  positivity

theorem up_one (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    0 < left (x+2) (x+3) 1 0 0 z := by
  have h : 0 ≤ (x^5/60) * (1-z^2) := mul_nonneg (by positivity) (by nlinarith)
  refine lt_of_le_of_lt h ?_
  rw [← sub_pos]
  unfold left b2 b3 b4 b5
  ring_nf
  positivity

theorem up_band (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    0 < left (x+y+2) (2*x+y+4) (x+2) 0 0 z := by
  have h : 0 ≤ (y^5/60) * (1-z^2) := mul_nonneg (by positivity) (by nlinarith)
  refine lt_of_le_of_lt h ?_
  rw [← sub_pos]
  unfold left b2 b3 b4 b5
  ring_nf
  positivity

theorem up_two (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 < left (x+2) (2*x+5) (x+3) 1 0 z := by
  unfold left b2 b3 b4 b5
  ring_nf
  positivity

theorem up_second_band (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < left (x+y+2) (3*x+2*y+6) (2*x+y+4) (x+2) 0 z := by
  unfold left b2 b3 b4 b5
  ring_nf
  positivity

theorem up_long (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < left (x+2) (3*x+y+6) (2*x+y+4) (x+y+2) y z := by
  unfold left b2 b3 b4 b5
  ring_nf
  positivity

theorem base_short (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < middle (x+y+2) (x+2) 0 0 z 0 := by
  unfold middle b2 b3 b4
  ring_nf
  positivity

theorem base_one (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 < middle (x+2) (x+3) 1 0 z 0 := by
  unfold middle b2 b3 b4
  ring_nf
  positivity

theorem base_band (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < middle (x+y+2) (2*x+y+4) (x+2) 0 z 0 := by
  unfold middle b2 b3 b4
  ring_nf
  positivity

theorem base_tail (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < middle (x+2) (2*x+y+4) (x+y+2) y z 0 := by
  unfold middle b2 b3 b4
  ring_nf
  positivity

theorem down_short (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < middle (x+y+1) (x+1) 0 0 z 1 := by
  unfold middle b2 b3 b4
  ring_nf
  positivity

theorem down_one (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 < middle (x+2) (x+3) 1 0 z 1 := by
  unfold middle b2 b3 b4
  ring_nf
  positivity

theorem down_band (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < middle (x+y+2) (2*x+y+4) (x+2) 0 z 1 := by
  unfold middle b2 b3 b4
  ring_nf
  positivity

theorem down_tail (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < middle (x+2) (2*x+y+4) (x+y+2) y z 1 := by
  unfold middle b2 b3 b4
  ring_nf
  positivity

theorem dual_short (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < right (x+y+3) (x+3) 0 0 z := by
  unfold right b3 b5
  ring_nf
  positivity

theorem dual_one (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 < right (x+2) (x+3) 1 0 z := by
  unfold right b3 b5
  ring_nf
  positivity

theorem dual_band (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < right (x+y+2) (2*x+y+4) (x+2) 0 z := by
  unfold right b3 b5
  ring_nf
  positivity

theorem dual_tail (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < right (x+2) (2*x+y+4) (x+y+2) y z := by
  unfold right b3 b5
  ring_nf
  positivity

end Patterns.Weighted.First
