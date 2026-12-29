import Patterns.AxisFlowTransportFiveGeom

/-!
# The five terms of an endpoint window

At length at least four, each term of the window dominates
the appropriate power times the earliest coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_window (ht : 4 ≤ t) (s q : ℕ) :
    fiveSum ((s:ℝ)/t)*boxes 5 s q (t-4) ≤ boxes 5 s (q+1) t := by
  have ht' : 0 < t := by omega
  have he (i : ℕ) (hi : i ≤ 4) :
      (1+(s:ℝ)/t)^i*boxes 5 s q (t-4) ≤ boxes 5 s q (t-(4-i)) := by
    rw [show t-(4-i)=t-4+i by omega]
    exact box_power 5 q ht' (by omega)
  have h₁ := he 1 (by decide)
  have h₂ := he 2 (by decide)
  have h₃ := he 3 (by decide)
  have h₄ := he 4 (by decide)
  norm_num at h₁ h₂ h₃ h₄
  rw [boxes,gate_eval,fiveSum]
  norm_num [sum_range_succ,ht,show 1 ≤ t by omega,show 2 ≤ t by omega,show 3 ≤ t by omega]
  linarith only [h₁,h₂,h₃,h₄]

end Patterns.Weighted.AxisFlow
