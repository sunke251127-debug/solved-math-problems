import Patterns.StripOrder

/-! Every shift from zero to the full dimer delay can
be compared before summing. The same comparison controls a free extension. -/

noncomputable section
namespace Patterns.Weighted.Strip
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable (m : Model) (p s n : ℕ)

theorem raise (i : ℕ) :
    unitPart ⊛ track m p i s = track m p i (s+1) := by
  rw [← tiled_track,← tiled_track,Length.swap]
  rfl

theorem forward (hp : 3 ≤ p) (hb : m.boundary=0 ∨ m.boundary=1)
    (i : ℕ) (hi : i ≤ s+1) :
    row m p s n i 0 * row m p (s+1) n (i+1) 0 ≤
      row m p s n (i+1) 0 * row m p (s+1) n i 0 := by
  change track m p i s (n+1)*track m p (i+1) (s+1) (n+1) ≤
    track m p (i+1) s (n+1)*track m p i (s+1) (n+1)
  rw [← raise,← raise]
  unfold convolve
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun a _ => ?_
  linarith only [mul_le_mul_of_nonneg_left
    ((bracket m p s hp hb i hi).1 (n+1-a) (n+1) (by omega)) (unit_kernel.nn a)]

theorem minor (hp : 3 ≤ p) (hb : m.boundary=0 ∨ m.boundary=1)
    {i a b : ℕ} (hi : i ≤ s+1) (hab : a ≤ b) :
    row m p s n i a*row m p s n (i+1) b ≤
    row m p s n i b*row m p s n (i+1) a := by
  simp only [← track_at]
  exact (bracket m p s hp hb i hi).1 _ _ (by omega)

def spread (i a : ℕ) := ∑ q ∈ range p, row m p s n i (a+q+1)

theorem spread_left (hp : 3 ≤ p) (hb : m.boundary=0 ∨ m.boundary=1)
    {i : ℕ} (hi : i ≤ s+1) (a : ℕ) :
    row m p s n i a*spread m p s n (i+1) a ≤
    spread m p s n i a*row m p s n (i+1) a := by
  rw [spread,spread,mul_sum,sum_mul]
  exact sum_le_sum fun _ _ => minor m p s n hp hb hi (by omega)

theorem spread_right (hp : 3 ≤ p) (hb : m.boundary=0 ∨ m.boundary=1)
    {i : ℕ} (hi : i ≤ s+1) (a : ℕ) :
    spread m p s n i a*row m p s n (i+1) (a+p) ≤
    row m p s n i (a+p)*spread m p s n (i+1) a := by
  rw [spread,spread,mul_sum,sum_mul]
  exact sum_le_sum fun q h => minor m p s n hp hb hi (by have := mem_range.mp h; omega)

theorem start (a : ℕ) :
    row m p s n 1 a=spread m p s n 0 a+m.boundary*row m p s n 0 a := by
  simp only [row,spread]

theorem advance (i a : ℕ) :
    row m p s n (i+2) a=spread m p s n (i+1) a+m.z*row m p s n i (a+p) := rfl

end Patterns.Weighted.Strip
