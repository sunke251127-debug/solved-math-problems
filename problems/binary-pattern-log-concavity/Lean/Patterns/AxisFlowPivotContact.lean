import Patterns.AxisFlowPivotBinomial

/-!
# A lower bound for the geometric sum at contact

The closed geometric sum and the binomial estimate have
the same leading power after rescaling.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WindowSlope

theorem contact (hm : 5 ≤ m) (ha : 0 < A) (he : ((m:ℝ)+2)*A=m) :
    ((m:ℝ)+1)*(m+2)*A^m ≤ windowGeometric (m+1) A := by
  have hn : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hu : (2/(m:ℝ)+1)*A=1 := by
    field_simp
    linarith only [he]
  have hl := mul_le_mul_of_nonneg_right (intercept hm) (pow_nonneg ha.le m)
  rw [mul_assoc _ ((_+1)^m),← mul_pow,hu,one_pow,mul_one] at hl
  have hh := geometric_closed A (m+1)
  rw [Nat.cast_succ,pow_succ A (m+1),pow_succ A m] at hh
  have hf : ((m:ℝ)+2)^2*(1-A)^2=4 := by
    rw [← mul_pow,show ((m:ℝ)+2)*(1-A)=2 by linarith only [he]]
    norm_num
  have hx := congrArg (fun z : ℝ => ((m:ℝ)+2)^2*z) hh
  dsimp only at hx
  rw [← mul_assoc,hf] at hx
  have hy := congrArg (fun z : ℝ => ((m:ℝ)+2)^2*z*A^m) he
  have hz := congrArg (fun z : ℝ => ((m:ℝ)+1)*z^2*A^m) he
  linarith only [hl,hx,hy,hz]

end WindowSlope

end Patterns.Weighted.AxisFlow
