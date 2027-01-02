import Patterns.AxisFlowSixWindowStep

/-!
# Iteration of the stronger shift

Keep the gain proportional to the number of shifts, with the final level as denominator.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixWindow

theorem repeat_delay (hs : 4 ≤ s) (hq : q+2*d ≤ s) (ht : t+4*d ≤ s+q+1) :
    (((s:ℝ)+q+2*d)+d)*(((t:ℝ)+1)*(t+2)*scoreRate 6 s q t) ≤
      ((s:ℝ)+q+2*d)*((((t+4*d:ℕ):ℝ)+1)*(((t+4*d:ℕ):ℝ)+2)*
        scoreRate 6 s (q+2*d) (t+4*d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he := step hs (by omega : q+2*d+2 ≤ s) (by omega : t+4*d+4 ≤ s+(q+2*d)+1)
    rw [show ((q+2*d:ℕ):ℝ)=(q:ℝ)+2*d by simp] at he
    have hh := WindowSlope.iterate (by decide : 5 ≤ 6) hs (by omega : q+2*d ≤ s) t
    rw [show (6:ℕ)-2=4 by decide] at hh
    rw [Nat.mul_succ 2,Nat.mul_succ 4,← Nat.add_assoc t,← Nat.add_assoc q,Nat.cast_succ]
    linarith only [he,hh,ih (by omega) (by omega)]

end SixWindow

end Patterns.Weighted.AxisFlow
