import Patterns.AxisFlowPackSixRest

/-!
# Three cones and two integer strips for later times

Three cones cover the range up to 3x. The next two integer
times have separate polynomial checks.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Packed

variable {e : ℕ} {a b c d : ℝ}

namespace SixCheck

set_option maxHeartbeats 3000000 in
theorem cone7 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    region false e (b+c) d (a+c+d) (3*b) := by
  unfold region
  rw [← numeral_eq e]
  refine FiveCheck.four_offsets (fun r =>
    form false (1+(varB+varC)) (varD) (1+(varA+varC+varD)) (3*varB)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,d)) he ⟨ha,hb,hc,hd⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

set_option maxHeartbeats 3000000 in
theorem cone8 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    region false e (a+b+2*d) (c+d) (b+c) (3*a+6*d) := by
  unfold region
  rw [← numeral_eq e]
  refine FiveCheck.four_offsets (fun r =>
    form false (1+(varA+varB+2*varD)) (varC+varD) (1+(varB+varC)) (3*varA+6*varD)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,d)) he ⟨ha,hb,hc,hd⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

set_option maxHeartbeats 3000000 in
theorem cone9 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    region false e (a+b+c+2*d) d b (3*a+2*c+6*d) := by
  unfold region
  rw [← numeral_eq e]
  refine FiveCheck.four_offsets (fun r =>
    form false (1+(varA+varB+varC+2*varD)) (varD) (1+(varB)) (3*varA+2*varC+6*varD)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,d)) he ⟨ha,hb,hc,hd⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

set_option maxHeartbeats 3000000 in
theorem strip1 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    region false e a b c (3*a+1) := by
  unfold region
  rw [← numeral_eq e]
  refine FiveCheck.four_offsets (fun r =>
    form false (1+(varA)) (varB) (1+(varC)) (3*varA+1)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,0)) he ⟨ha,hb,hc,le_rfl⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

set_option maxHeartbeats 3000000 in
theorem strip2 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    region false e a b c (3*a+2) := by
  unfold region
  rw [← numeral_eq e]
  refine FiveCheck.four_offsets (fun r =>
    form false (1+(varA)) (varB) (1+(varC)) (3*varA+2)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,0)) he ⟨ha,hb,hc,le_rfl⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

end SixCheck

end Patterns.Weighted.AxisFlow
