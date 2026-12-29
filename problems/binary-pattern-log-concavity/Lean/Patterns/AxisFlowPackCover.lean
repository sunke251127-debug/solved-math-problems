import Patterns.AxisFlowPackModel

/-!
# Using one rational interval of the certificate

The last interval can have d = 0. The strict right endpoint
leaves only finite values of x, and b > 0 supplies a positive
denominator even when the geometric mean is zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset Polynomial

variable {p a b c d w : ℕ} {g t : ℝ}

def Covered (p : ℕ) (g : ℝ) : Prop :=
  ∃ u y : ℝ, 0 < u ∧ g*u = y ∧ Nonnegative (form p u y)

theorem cover (ht : test p a b c d w = true) (hb : 0 < b)
    (hl : (a:ℝ) ≤ b*g) (hr : (d:ℝ)*g < c) : Covered p g := by
  let x := ((b:ℝ)*g-a)/(c-d*g)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le)
  refine ⟨b+d*x,a+c*x,by positivity,?_,(agrees_chart p a b c d x).certified (w:=w) (n:=6*p+5) hx ht⟩
  have he : x*(c-d*g) = (b:ℝ)*g-a := div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
  linear_combination -he

theorem Covered.bound (h : Covered p g) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ u y : ℝ, 0 < u ∧ g*u = y ∧ 0 ≤ valueAt (form p u y) t := by
  obtain ⟨u,y,h₁,h₂,h₃⟩ := h
  exact ⟨u,y,h₁,h₂,h₃.bound ht hu⟩

end Packed
end Patterns.Weighted.AxisFlow
