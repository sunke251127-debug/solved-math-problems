import Patterns.AxisFlowPackFiveForm

/-!
# The three strips just beyond the last cone

Let x equal q−1. The range 2t+1 < 5q extends three integers
past 2t = 5x. The parity of x determines which substitutions are
possible. The fourth coordinate is the score offset and can be
any nonnegative real in these three comparisons.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace FiveCheck
open Packed

variable {a b c d : ℝ}

set_option maxHeartbeats 1000000 in
theorem strip1 (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ form false (2+2*a) b (1+c) (5*a+3) d := by
  refine Term.nonneg (form false (2+2*varA) varB (1+varC) (5*varA+3) varD)
    (k:=92) ?_ (x:=(a,b,c,d)) ⟨ha,hb,hc,hd⟩
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem strip2 (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ form false (1+2*a) b (1+c) (5*a+1) d := by
  refine Term.nonneg (form false (1+2*varA) varB (1+varC) (5*varA+1) varD)
    (k:=92) ?_ (x:=(a,b,c,d)) ⟨ha,hb,hc,hd⟩
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem strip3 (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ form false (2+2*a) b (1+c) (5*a+4) d := by
  refine Term.nonneg (form false (2+2*varA) varB (1+varC) (5*varA+4) varD)
    (k:=92) ?_ (x:=(a,b,c,d)) ⟨ha,hb,hc,hd⟩
  decide +kernel

end FiveCheck
end Patterns.Weighted.AxisFlow
