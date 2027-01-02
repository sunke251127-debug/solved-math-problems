import Patterns.AxisFlowPackFiveCredit

/-!
# Comparing the certified ratio with the forward product

Either the original or the improved bound can be used. In the
second case the hypothesis supplies enough length for the improved
comparison on the first d−1 steps.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace FiveCheck
open Packed

variable {s q d t : ℕ}

theorem scaled_le (bonus : Bool) (hs : 4 ≤ s) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hb : bonus=true → 2*(t+3*(d-1)) ≤ s) :
    fiveScaled s q t d ≤ factor bonus s q d t := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  cases bonus with
  | false =>
    apply le_of_le_of_eq (five_scaled_le s q t d)
    simp only [factor,up,down,Bool.false_eq_true,if_false,fiveAhead,fiveLead,fivePace]
    field_simp
  | true =>
    have hv : 0 < 5*(s:ℝ)+7*(d-1) := by linarith only [hs',hd']
    rw [fiveScaled,if_pos (hb rfl),Nat.cast_sub hd,Nat.cast_one]
    apply le_of_eq
    simp only [factor,up,down,if_true,fiveAhead,fiveLead,fivePace]
    field_simp

end FiveCheck
end Patterns.Weighted.AxisFlow
