import Patterns.AxisFlowPackSixForm

/-!
# Four subdivisions of the early range

These cases cover nonnegative coordinates with t+2z ≤ 2x.
Each comparison is checked for all four possible row offsets.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Packed

variable {e : ℕ} {a b c d : ℝ}

namespace SixCheck

set_option maxHeartbeats 3000000 in
theorem cone1 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    region true e (a+c+4*d) (b+d) c (4*d) := by
  unfold region
  rw [← numeral_eq e]
  refine FiveCheck.four_offsets (fun r =>
    form true (1+(varA+varC+4*varD)) (varB+varD) (1+(varC)) (4*varD)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,d)) he ⟨ha,hb,hc,hd⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

set_option maxHeartbeats 3000000 in
theorem cone2 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    region true e (a+4*b+c+d) b c (4*b+d) := by
  unfold region
  rw [← numeral_eq e]
  refine FiveCheck.four_offsets (fun r =>
    form true (1+(varA+4*varB+varC+varD)) (varB) (1+(varC)) (4*varB+varD)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,d)) he ⟨ha,hb,hc,hd⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

set_option maxHeartbeats 3000000 in
theorem cone3 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    region true e (4*a+c+d) (a+b) c (4*a+2*d) := by
  unfold region
  rw [← numeral_eq e]
  refine FiveCheck.four_offsets (fun r =>
    form true (1+(4*varA+varC+varD)) (varA+varB) (1+(varC)) (4*varA+2*varD)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,d)) he ⟨ha,hb,hc,hd⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

set_option maxHeartbeats 3000000 in
theorem cone4 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    region true e (a+4*b+c+d) b c (a+4*b+2*d) := by
  unfold region
  rw [← numeral_eq e]
  refine FiveCheck.four_offsets (fun r =>
    form true (1+(varA+4*varB+varC+varD)) (varB) (1+(varC)) (varA+4*varB+2*varD)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,d)) he ⟨ha,hb,hc,hd⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

end SixCheck

end Patterns.Weighted.AxisFlow
