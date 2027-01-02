import Patterns.AxisFlowPackFiveForm

/-!
# Width-five polynomial on cones 8 through 11

The arguments of covers give the four coordinates as linear
forms in the nonnegative cone parameters. The second disjunct
also records the range in which the stronger growth bound applies.
The kernel checks all four score offsets.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace FiveCheck
open Packed

variable {e : ℕ} {a b c d : ℝ}

set_option maxHeartbeats 2000000 in
theorem cone08 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (4*a+2*b+2*d) (4*b) (a+c+d) (5*b+d) := by
  left
  rw [← numeral_eq e]
  refine four_offsets (fun r =>
    form false (1+(4*varA+2*varB+2*varD)) (4*varB) (1+(varA+varC+varD)) (5*varB+varD)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,d)) he ⟨ha,hb,hc,hd⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

set_option maxHeartbeats 2000000 in
theorem cone09 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (4*a+2*b+2*c+2*d) (4*b) (a+c) (5*b+c+d) := by
  left
  rw [← numeral_eq e]
  refine four_offsets (fun r =>
    form false (1+(4*varA+2*varB+2*varC+2*varD)) (4*varB) (1+(varA+varC)) (5*varB+varC+varD)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,d)) he ⟨ha,hb,hc,hd⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

set_option maxHeartbeats 2000000 in
theorem cone10 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (2*a+2*b+2*c+2*d) (4*b) c (a+5*b+c+5*d) := by
  left
  rw [← numeral_eq e]
  refine four_offsets (fun r =>
    form false (1+(2*varA+2*varB+2*varC+2*varD)) (4*varB) (1+varC) (varA+5*varB+varC+5*varD)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,d)) he ⟨ha,hb,hc,hd⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

set_option maxHeartbeats 2000000 in
theorem cone11 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (2*a+2*b+2*d) (4*b) (a+c) (a+5*b+5*d) := by
  left
  rw [← numeral_eq e]
  refine four_offsets (fun r =>
    form false (1+(2*varA+2*varB+2*varD)) (4*varB) (1+(varA+varC)) (varA+5*varB+5*varD)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,d)) he ⟨ha,hb,hc,hd⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

end FiveCheck
end Patterns.Weighted.AxisFlow
