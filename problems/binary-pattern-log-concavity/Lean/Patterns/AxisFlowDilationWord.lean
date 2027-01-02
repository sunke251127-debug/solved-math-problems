import Patterns.AxisFlowDilationMix
import Patterns.AxisBandNeighbors

/-!
# A single-letter identity for actual word counts

The extra term uses one more slot at the same free
degree. The two occurrences of a shifted argument
refer to the length one letter earlier.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n i k t : ℕ} {c : Center} {z x y : ℝ}

def rim (c : Center) (n i : ℕ) (z : ℝ) :=
  leading c n i z + c.p*mix marked (boundary c) c.p n
    (i+degreeShift c) (i+rowShift c+1) (offset c+1) z

def available (c : Center) (n : ℕ) := (n:ℝ)-offset c

def required (c : Center) (i : ℕ) :=
  ((i+degreeShift c:ℕ):ℝ)+↑(i+rowShift c:ℕ)

theorem at_count (c : Center) (hn : 1 ≤ n) (i : ℕ) (hz : 0 ≤ z) :
    atLength main c n i z = counts c z n i :=
  original (resize c n hn) i hz

theorem dilate_counts (c : Center) (hn : 1 ≤ n) (i : ℕ) (hz : 0 ≤ z) :
    (available c (n+1)-required c i)*counts c z (n+1) i -
        available c (n+1)*counts c z n i + rim c (n+1) i z =
      ((c.p:ℝ)-2)*z*atLength marked c (n+1) i z - c.p*z*atLength marked c n i z := by
  have he := dilate_mix (boundary c) c.p (n+1) (i+degreeShift c)
    (i+rowShift c) (offset c) z
  have hm (j : ℕ) : mix main (boundary c) c.p (n+1) (i+degreeShift c) j (offset c+1) z =
      mix main (boundary c) c.p n (i+degreeShift c) j (offset c) z := by
    simp only [mix,front,move]
  have ht (j : ℕ) : mix marked (boundary c) c.p (n+1) (i+degreeShift c) j (offset c+1) z =
      mix marked (boundary c) c.p n (i+degreeShift c) j (offset c) z := by
    simp only [mix,front,move_mark]
  rw [hm,ht (i+rowShift c)] at he
  rw [← at_count c (by omega : 1 ≤ n+1) i hz,← at_count c hn i hz]
  unfold dilation at he
  unfold available required atLength rim leading
  linarith only [he]

theorem required_neighbors (c : Center) :
    required c (c.k-1) = required c c.k-2 ∧
    required c (c.k+1) = required c c.k+2 := by
  have hk := c.hk
  unfold required
  push_cast [Nat.cast_sub hk]
  constructor <;> ring

end Patterns.Weighted.AxisFlow
