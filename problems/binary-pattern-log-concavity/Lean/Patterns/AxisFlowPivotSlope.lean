import Patterns.AxisFlowPivotTangent

/-!
# The slope at the rational contact point

Set A = m/(m+2). At this point the weighted first moment
telescopes, leaving just the last summand.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WindowSlope

theorem tilt_partial (he : ((m:ℝ)+2)*A=m) (b : ℕ) :
    2*(∑ i ∈ range b, ((i:ℝ)+1)*((m:ℝ)-i)*A^i) =
      ((m:ℝ)+2)*b*(b+1:ℝ)*A^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,mul_add,ih,pow_succ,Nat.cast_succ]
    linarith only [congrArg (fun z : ℝ => z*((b:ℝ)+1)*(b+2)*A^b) he]

theorem tilt_exact (he : ((m:ℝ)+2)*A=m) :
    2*tilt m A = ((m:ℝ)+2)^2*(m+1)*A^(m+1) := by
  rw [tilt,tilt_partial he,Nat.cast_succ]
  ring

theorem geometric_closed (A : ℝ) (b : ℕ) :
    (1-A)^2*windowGeometric b A = 1-((b:ℝ)+1)*A^b+b*A^(b+1) := by
  unfold windowGeometric
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ,pow_succ A (b+1),pow_succ]
    ring

end WindowSlope

end Patterns.Weighted.AxisFlow
