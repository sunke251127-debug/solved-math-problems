import Patterns.AxisFlowPivotContact

/-!
# A uniform slope for all widths from seven

Combine the contact value and slope. The resulting constant
is twice the width reduction divided by the original width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WindowSlope

theorem line (hm : 5 ≤ m) (hx : 0 ≤ x) :
    ((m:ℝ)+2)^2*(m+1)*(1-x)*x^m ≤ 2*windowGeometric (m+1) x := by
  let a := (m:ℝ)/((m:ℝ)+2)
  have ha : 0 < a := div_pos (by exact_mod_cast (show 0 < m by omega)) (by positivity)
  have he : ((m:ℝ)+2)*a=m := mul_div_cancel₀ _ (by positivity)
  have hh := mul_le_mul_of_nonneg_left (contact hm ha he)
    (show 0 ≤ x^m*a by positivity)
  have hl := congrArg (fun z : ℝ => x^m*(a-x)*z) (tilt_exact he)
  have hu := congrArg (fun z : ℝ => z*((m:ℝ)+2)*(m+1)*a^(m+1)*x^m) he
  apply le_of_mul_le_mul_left _ (pow_pos ha (m+1))
  rw [pow_succ a m] at hl hu
  have ht := tangent ha.le hx m
  rw [pow_succ a m] at ht ⊢
  linarith only [hh,hl,hu,ht]

theorem geometric (hp : 7 ≤ p) (hx : 0 ≤ x) :
    (p:ℝ)*(p-1:ℝ)*(p-2:ℝ)*(1-x)*x^(p-2) ≤
      (2-4/(p:ℝ))*windowGeometric (p-1) x := by
  have hh := line (by omega : 5 ≤ p-2) hx
  rw [show p-2+1=p-1 by omega,Nat.cast_sub (by omega : 2 ≤ p)] at hh
  push_cast at hh
  have hn : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (p:ℝ)-2 by
    exact sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ p by omega)))]

end WindowSlope

end Patterns.Weighted.AxisFlow
