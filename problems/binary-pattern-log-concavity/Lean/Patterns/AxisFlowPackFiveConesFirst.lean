import Patterns.AxisFlowPackFiveForm

/-!
# Width-five polynomial on cones 1 through 4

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
theorem cone01 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (a+6*d) (b+2*c+4*d) c (5*d) := by
  refine Or.inr ⟨by linarith only [ha,hb,hc,hd],?_⟩
  rw [← numeral_eq e]
  refine four_offsets (fun r =>
    form true (1+(varA+6*varD)) (varB+2*varC+4*varD) (1+varC) (5*varD)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,d)) he ⟨ha,hb,hc,hd⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

set_option maxHeartbeats 2000000 in
theorem cone02 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (6*a+2*d) (4*a+b+2*c+4*d) c (5*a+5*d) := by
  refine Or.inr ⟨by linarith only [ha,hb,hc,hd],?_⟩
  rw [← numeral_eq e]
  refine four_offsets (fun r =>
    form true (1+(6*varA+2*varD)) (4*varA+varB+2*varC+4*varD) (1+varC) (5*varA+5*varD)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,d)) he ⟨ha,hb,hc,hd⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

set_option maxHeartbeats 2000000 in
theorem cone03 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (a+4*c+6*d) (2*b+4*d) (b+c) (5*d) := by
  refine Or.inr ⟨by linarith only [ha,hb,hc,hd],?_⟩
  rw [← numeral_eq e]
  refine four_offsets (fun r =>
    form true (1+(varA+4*varC+6*varD)) (2*varB+4*varD) (1+(varB+varC)) (5*varD)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,d)) he ⟨ha,hb,hc,hd⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

set_option maxHeartbeats 2000000 in
theorem cone04 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    covers e (6*a+4*c+2*d) (4*a+2*b+4*d) (b+c) (5*a+5*d) := by
  refine Or.inr ⟨by linarith only [ha,hb,hc,hd],?_⟩
  rw [← numeral_eq e]
  refine four_offsets (fun r =>
    form true (1+(6*varA+4*varC+2*varD)) (4*varA+2*varB+4*varD) (1+(varB+varC)) (5*varA+5*varD)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,d)) he ⟨ha,hb,hc,hd⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

end FiveCheck
end Patterns.Weighted.AxisFlow
