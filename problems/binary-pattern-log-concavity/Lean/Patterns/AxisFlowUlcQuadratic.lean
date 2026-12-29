import Patterns.AxisFlowUlcSharp

/-!
# A completed square with a variable first-moment saving

The discriminant vanishes at k = 8c/(8c−1). This keeps the proof
uniform in the number of free coordinates without a case split on
the width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem sharp_discriminant {c k : ℝ} (hc : 1 < 8*c) (hk : k*(8*c-1) = 8*c)
    (A B : ℝ) : (A+B)^2 ≤ k*(A^2+A*B+2*c*B^2) := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hc)
  have hh := congrArg (fun t : ℝ => t*(A^2+A*B+2*c*B^2)) hk
  change k*(8*c-1)*(A^2+A*B+2*c*B^2) = _ at hh
  linarith only [hh,sq_nonneg (A-(4*c-1)*B)]

theorem sharp_scalar {c k : ℝ} (hc : 1 < 8*c) (hp : 0 < k) (hk : k*(8*c-1) = 8*c)
    (hu : 0 ≤ x) (hx : x ≤ 1) (hb : 0 ≤ B) (C Z : ℝ) :
    2*C*((2*x*(1-x)+B)*Z-c*C*B^2) ≤ k*(C*x+Z)^2 := by
  let a := 2*x*(1-x)
  have ha : 0 ≤ a := mul_nonneg (by positivity) (sub_nonneg.mpr hx)
  have he : 2*a*x+2*B*x-a^2-a*B = 2*(a+B)*x^2 := by unfold a; ring
  have hh : (a+B)^2 ≤ k*(2*(a+B)*x+2*c*B^2) := by
    apply (sharp_discriminant hc hk a B).trans
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith only [he,show 0 ≤ 2*(a+B)*x^2 by positivity]
  change 2*C*((a+B)*Z-c*C*B^2) ≤ k*(C*x+Z)^2
  apply le_of_mul_le_mul_left _ hp
  linarith only [sq_nonneg (k*(C*x+Z)-C*(a+B)),mul_le_mul_of_nonneg_left hh (sq_nonneg C)]

end Patterns.Weighted.AxisFlow
