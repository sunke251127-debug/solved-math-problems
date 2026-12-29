import Patterns.AxisFlowPackCoordinates
import Patterns.AxisFlowThinWeight

/-!
# Removing the two powers contributed by the word sum

The restriction to widths at least two enters here.
Cancel the common square before substituting the chart.
This keeps the transformed activity polynomial homogeneous.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

variable {p : ℕ} {g x y u z t e a b w k d m r l : ℝ}

theorem share_cancel (hp : 2 ≤ p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    4*z*x^(p-2)*(1-x)^2*Density.share p x z^2 =
      (1-Density.share p x z^2)*(1-x^p)^2 := by
  have hw : Density.words p x*(1-x) = x*(1-x^p) :=
    div_mul_cancel₀ _ (sub_pos.mpr hu).ne'
  have hm : x^(p-2)*x^2 = x^p := by rw [← pow_add,Nat.sub_add_cancel hp]
  apply mul_left_cancel₀ (sq_pos_of_pos hx).ne'
  calc
    _ = 4*z*(x^(p-2)*x^2)*Density.share p x z^2*(1-x)^2 := by ring
    _ = (1-Density.share p x z^2)*(Density.words p x*(1-x))^2 := by
      rw [hm,thin_identity p hx hz,mul_pow,mul_assoc]
    _ = _ := by rw [hw]; ring

theorem Point.shift (h : Point p x u y) :
    y^(p-2)*(u*u) = x^(p-2)*(1-x)^2*whole p u y := by
  have hw : (u+y)^(p-2)*(u+y)^2 = whole p u y := by
    rw [← pow_add,Nat.sub_add_cancel h.width,whole]
  calc
    _ = (x*(u+y))^(p-2)*((1-x)*(u+y))^2 := by rw [h.first,h.second,sq u]
    _ = x^(p-2)*(1-x)^2*((u+y)^(p-2)*(u+y)^2) := by
      rw [mul_pow,mul_pow]; ring
    _ = _ := by rw [hw]

theorem Point.action (h : Point p x u y) (z : ℝ) :
    z/1187800*activity p u y =
      4*z*x^(p-2)*(1-x)^2*whole p u y^2 := by
  rw [activity,mul_assoc (4751200:ℝ) _ (u*u),h.shift]
  ring

theorem Point.share_eq (h : Point p x u y) (hz : 0 < z) :
    Density.share p x z^2 * level p u y (z/1187800) = tail p u y^2 := by
  have hr := share_cancel h.width h.pos h.upper hz
  rw [level,h.action,h.truncated]
  linear_combination (whole p u y)^2 * hr

end Packed
end Patterns.Weighted.AxisFlow
