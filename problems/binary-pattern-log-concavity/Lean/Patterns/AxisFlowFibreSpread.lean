import Patterns.AxisFlowFibreRectangle

/-!
# Comparing the two ends of a bounded step

With the degree fixed, each delay in the bounded step lies
between the zero delay and the full dimer delay. Sum the
corresponding comparisons in both directions.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

variable (m p s n)

def spread (i a : ℕ) := ∑ q ∈ range p, row m p s n i (a+q+1)

theorem spread_left (h : RegularPairs p m.z)
    {i : ℕ} (hi : i ≤ s+1) (a : ℕ) :
    row m p s n i a*spread m p s n (i+1) a ≤
    spread m p s n i a*row m p s n (i+1) a := by
  rw [spread,spread,mul_sum,sum_mul]
  exact sum_le_sum fun _ _ => minor h hi (by omega)

theorem spread_right (h : RegularPairs p m.z)
    {i : ℕ} (hi : i ≤ s+1) (a : ℕ) :
    spread m p s n i a*row m p s n (i+1) (a+p) ≤
    row m p s n i (a+p)*spread m p s n (i+1) a := by
  rw [spread,spread,mul_sum,sum_mul]
  exact sum_le_sum fun q hq => minor h hi (by have := mem_range.mp hq; omega)

theorem start (a : ℕ) :
    row m p s n 1 a=spread m p s n 0 a+m.boundary*row m p s n 0 a := by
  simp only [row,spread]

theorem advance (i a : ℕ) :
    row m p s n (i+2) a=spread m p s n (i+1) a+m.z*row m p s n i (a+p) := rfl

end Fibre

end Patterns.Weighted.AxisFlow
