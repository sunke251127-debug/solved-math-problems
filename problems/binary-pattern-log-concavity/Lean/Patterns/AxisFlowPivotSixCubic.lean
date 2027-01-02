import Patterns.AxisFlowPivotSixRate

/-!
# A cubic bound for the retained placement ratio

The normalized deficit lies below one. Its square can pay
for a linear function whose coefficients are chosen for the
length estimate at width six.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixMoment

theorem cubic (hx : x ≤ 1) : (1-x)^2*(19+56*x) ≤ 20 := by
  linarith only [mul_nonneg (show 0 ≤ 81-56*x by linarith) (sq_nonneg (x-3/28))]

theorem penalty (hq : 0 < X) (hd : 1 ≤ Y) (ht : 0 ≤ x) :
    20*(4*X)*multiplier X x ≤
      (4*X+4*Y)*(19+56*((x+1)*(x+2)/(4*X*(2*x+4*Y+3)))) := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ Y=1+u := ⟨Y-1,by linarith,by ring⟩
  rw [he,multiplier]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem quadratic (ha : A ≤ X) (hx : 0 < X) (hy : 0 ≤ Y)
    (he : 20*B ≤ Y*(19+56*(A/X))) :
    (X-A)^2*B ≤ X^2*Y := by
  have hl := mul_le_mul_of_nonneg_left (cubic ((div_le_one hx).mpr ha)) hy
  have hh : (1-A/X)^2*B ≤ Y := by
    linarith only [hl,mul_le_mul_of_nonneg_left he (sq_nonneg (1-A/X))]
  field_simp at hh
  linarith only [hh]

theorem ratio (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D) (hw : 0 < X)
    (ht : B=A+D*X) (hy : 1 ≤ C*B/((C+D)*A))
    (he : 20*C*U ≤ (C+D)*(19+56*(A/(C*X)))) :
    (C*B/((C+D)*A)-1)^2*U ≤ D^2*X^2/(A*B)*(C*B/((C+D)*A)) := by
  have hh : A ≤ C*X := by
    rw [le_div_iff₀ (by positivity)] at hy
    apply le_of_mul_le_mul_left _ hd
    linarith only [hy,congrArg (fun z : ℝ => C*z) ht]
  have hl := quadratic hh (mul_pos hc hw) (add_pos hc hd).le (B:=C*U)
    (by linarith only [he])
  rw [show C*B/((C+D)*A)-1=D*(C*X-A)/((C+D)*A) by
    field_simp
    linarith only [congrArg (fun z : ℝ => C*z) ht]]
  have hu : (C*X-A)^2*U ≤ X^2*C*(C+D) := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [hl]
  field_simp
  linarith only [hu,mul_le_mul_of_nonneg_left hu (sq_nonneg D)]

end SixMoment

end Patterns.Weighted.AxisFlow
