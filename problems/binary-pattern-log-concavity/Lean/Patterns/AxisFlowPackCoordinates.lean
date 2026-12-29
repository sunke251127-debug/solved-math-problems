import Patterns.AxisFlowPackSurplus

/-!
# Homogeneous coordinates for the geometric distribution

Keep the denominator U arbitrary and positive. This
makes the analytic identities independent of the chosen
subinterval of the coefficient certificate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

variable {p : ℕ} {g x y u z t e a b w k d m r l : ℝ}

def whole (p : ℕ) (u y : ℝ) := (u+y)^p
def tail (p : ℕ) (u y : ℝ) := whole p u y-y^p
def activity (p : ℕ) (u y : ℝ) := 4751200*y^(p-2)*(u*u)*whole p u y
def level (p : ℕ) (u y t : ℝ) := tail p u y^2+t*activity p u y

structure Point (p : ℕ) (x u y : ℝ) : Prop where
  width : 2 ≤ p
  pos : 0 < x
  upper : x < 1
  den : 0 < u
  ratio : Density.geom x*u = y

theorem Point.y_pos (h : Point p x u y) : 0 < y := by
  rw [← h.ratio]
  exact mul_pos (Density.geom_pos h.pos h.upper) h.den

theorem Point.first (h : Point p x u y) : x*(u+y) = y := by
  have hh := h.ratio
  rw [Density.geom,div_mul_eq_mul_div,div_eq_iff (sub_pos.mpr h.upper).ne'] at hh
  linarith only [hh]

theorem Point.second (h : Point p x u y) : (1-x)*(u+y) = u := by
  linarith only [h.first]

theorem Point.truncated (h : Point p x u y) :
    tail p u y = (1-x^p)*whole p u y := by
  rw [tail,sub_mul,one_mul]
  have hh : x^p*whole p u y = y^p := by rw [whole,← mul_pow,h.first]
  rw [hh]

theorem Point.tail_pos (h : Point p x u y) : 0 < tail p u y := by
  rw [h.truncated,whole]
  exact mul_pos (sub_pos.mpr (pow_lt_one₀ h.pos.le h.upper (by have := h.width; omega)))
    (pow_pos (add_pos h.den h.y_pos) _)

theorem Point.total (h : Point p x u y) :
    whole p u y = (1+Density.geom (x^p))*tail p u y := by
  have hl : 0 < 1-x^p :=
    sub_pos.mpr (pow_lt_one₀ h.pos.le h.upper (by have := h.width; omega))
  rw [h.truncated,← mul_assoc,Density.geom,add_mul,div_mul_cancel₀ _ hl.ne']
  ring

theorem Point.level_pos (h : Point p x u y) (ht : 0 ≤ t) :
    0 < level p u y t := by
  have hu := h.den
  have hy := h.y_pos
  unfold level
  apply add_pos_of_pos_of_nonneg (sq_pos_of_pos h.tail_pos)
  unfold activity whole
  positivity

end Packed
end Patterns.Weighted.AxisFlow
