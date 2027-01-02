import Patterns.AxisFlowPivotDelay

/-!
# Split the factor for the excess slots

One factor is bounded by the binomial denominator ratio.
The other costs at most the square of one plus one quarter
of the relative displacement.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem spare_fraction (hl : 0 < L) (he : C ≤ L)
    (hu : 0 ≤ U) (hy : U ≤ Y) (hd : 0 ≤ D)
    (ht : C*U ≤ D*Y) (ha : x=0 ∨ C+x ≤ D) (hx : 0 ≤ x) :
    C*U*(1+x/L) ≤ D*Y := by
  rcases ha with rfl|ha
  · simpa using ht
  have hh : C*(1+x/L) ≤ D := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ha hl.le,mul_le_mul_of_nonneg_right he hx]
  rw [mul_right_comm]
  exact mul_le_mul hh hy hu hd

theorem spare_factor (hl : 0 < L) (hh : 2*x+X ≤ Y) :
    1+x/L ≤ (1+(Y-X)/(4*L))^2 := by
  field_simp
  linarith only [sq_nonneg (Y-X),mul_le_mul_of_nonneg_right hh hl.le]

theorem spare_cross (hx : 0 < X) (hl : 0 < L) (hd : 0 ≤ D)
    (hu : 0 ≤ U) (hy : U ≤ Y) (hc : 0 ≤ C) (he : C ≤ L)
    (ht : C*U ≤ D*Y) (ha : x=0 ∨ C+x ≤ D) (hn : 0 ≤ x)
    (hs : 2*x+X ≤ Y) (hh : B ≤ (1+x/L)^2*A) (hr : 0 ≤ A) :
    C*(U*B) ≤ upperFactor X Y (4*L)*(X*A*D) := by
  have h₁ := spare_fraction hl he hu hy hd ht ha hn
  have h₂ := spare_factor hl hs
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (mul_nonneg hd (hu.trans hy))
  rw [upperFactor,show Y/X*(1+(Y-X)/(4*L))^2*(X*A*D)=D*Y*(1+(Y-X)/(4*L))^2*A by
    field_simp]
  linarith only [mul_le_mul_of_nonneg_right h₃ hr,
    mul_le_mul_of_nonneg_left hh (mul_nonneg hc hu)]

end Patterns.Weighted.AxisFlow
