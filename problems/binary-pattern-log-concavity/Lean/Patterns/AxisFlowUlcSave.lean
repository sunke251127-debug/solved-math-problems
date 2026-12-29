import Patterns.AxisFlowUlcSum

/-!
# The uniform saving in the mixed term

Combining 28/75 of the first moment with 6/7 of the unshifted
mass leaves at least 5/16. The proof multiplies nonnegative factors
and never divides by the displacement.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem wedge_saved (hX : 0 ≤ X) (hY : 6/7*x^2*X ≤ Y)
    (hA : 28/75*B^2*D^2 ≤ A) :
    5/16*B^2*(D*x^2)^2*X ≤ A*(x^2*Y) := by
  have h1 : 0 ≤ Y := le_trans (by positivity) hY
  have h2 := mul_le_mul_of_nonneg_right hA (show 0 ≤ x^2*Y by positivity)
  have h3 := mul_le_mul_of_nonneg_left hY (show 0 ≤ B^2*D^2*x^2 by positivity)
  linarith only [h2,h3,show 0 ≤ B^2*D^2*x^4*X by positivity]

theorem HitBase.saved (h : HitBase f) (hs : 3 ≤ s) (d t : ℕ) :
    let u := pileRatio f (s+4) t
    let v := 1-u
    let Z := hitWedge d ⊛ hitPile f (s+2)
    ((s:ℝ)+2)*(prior Z (d+t)-u*Z (d+t)) +
      5/16*((d:ℝ)+2)^2*((d:ℝ)*v^2)^2*hitPile f (s+4) t ≤
      (2*u*v+(d:ℝ)*v^2)*Z (d+t) := by
  intro u v Z
  have he := h.six_sevenths (s:=s+2) (by omega) t
  have hh := wedge_saved (h.pile (s+4) t).le he (wedge_sum_floor d t)
  exact le_trans (add_le_add le_rfl hh) (h.wedge_sum d s t)

theorem wedge_scalar (hu : 0 ≤ x) (hx : x ≤ 1) (hB : 0 ≤ B) (C Z : ℝ) :
    2*C*((2*x*(1-x)+B)*Z-5/16*C*B^2) ≤ 5/3*(C*x+Z)^2 := by
  let A := 2*x*(1-x)
  have ha : 0 ≤ A := mul_nonneg (by positivity) (sub_nonneg.mpr hx)
  have he :
      5/3*(C*x+Z)^2 - 2*C*((A+B)*Z-5/16*C*B^2) =
        5/3*(C*x+Z-3/5*C*(A+B))^2 + C^2*((4*A-B)^2/40+2*(A+B)*x^2) := by
    unfold A
    ring
  apply sub_nonneg.mp
  rw [he]
  positivity

end Patterns.Weighted.AxisFlow
