import Patterns.AxisFlowFibreEvenRatio

/-!
# A square from the retained terms

Write the slack in the even binomial ratio as a separate
nonnegative variable. This also treats the fourth row once
its extra term has been retained.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

set_option maxHeartbeats 800000 in
theorem retained_square (hi : 2 ≤ i) (hx : 0 ≤ x) (ht : 2*x ≤ (2*(i:ℝ)+5)*y) :
    3*(2*(i:ℝ)+3)*x*(x+y) ≤
    (((i:ℝ)+1)*(x+y)+(1+((i:ℝ)+1)*(i+2)/2)*y)^2 := by
  have hc : 0 < 2*(i:ℝ)+5 := by positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  let u := (2*(i:ℝ)+5)*y-2*x
  have hu : 0 ≤ u := sub_nonneg.mpr ht
  have ha : (2*(i:ℝ)+5)*y = 2*x+u := by unfold u; ring
  calc
    _ = 3*(2*(i:ℝ)+3)*((2*(i:ℝ)+5)*x)*((2*(i:ℝ)+5)*x+(2*x+u)) := by rw [← ha]; ring
    _ ≤ (((i:ℝ)+1)*((2*(i:ℝ)+5)*x+(2*x+u))+
        (1+((i:ℝ)+1)*(i+2)/2)*(2*x+u))^2 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
      push_cast
      rw [← sub_nonneg]
      ring_nf
      positivity
    _ = _ := by rw [← ha]; ring

theorem fourth_square (hx : 0 ≤ x) (ht : 2*x ≤ 7*y) :
    15*x*(x+y) ≤ (3*x+5*y)^2 := by
  have hu : 0 ≤ 7*y-2*x := sub_nonneg.mpr ht
  have hy : 0 ≤ y := by linarith
  linarith only [mul_nonneg hx hu,sq_nonneg y,mul_nonneg hy hu]

theorem fourth_credit (hx : 0 ≤ x) (ht : 2*x ≤ 7*y) (z : ℝ) :
    z*(3*x+5*y) ≤ z*(2*x+(5+z)*y)+x := by
  have ha : 0 ≤ 4*y-x := by linarith
  linarith only [mul_nonneg (sq_nonneg (z-2)) hx,mul_nonneg (sq_nonneg z) ha]

end Fibre

end Patterns.Weighted.AxisFlow
