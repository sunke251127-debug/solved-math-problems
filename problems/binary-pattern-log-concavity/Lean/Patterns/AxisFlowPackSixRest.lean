import Patterns.AxisFlowPackSixFirst

/-!
# The two remaining early regions

The smaller hit count supplies the remaining length whenever
the contribution from x has been exhausted.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Packed

variable {e : ℕ} {a b c d : ℝ}

namespace SixCheck

set_option maxHeartbeats 3000000 in
theorem cone5 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    region true e (b+c) (a+d) b (2*c+2*d) := by
  unfold region
  rw [← numeral_eq e]
  refine FiveCheck.four_offsets (fun r =>
    form true (1+(varB+varC)) (varA+varD) (1+(varB)) (2*varC+2*varD)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,d)) he ⟨ha,hb,hc,hd⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

set_option maxHeartbeats 3000000 in
theorem cone6 (he : e ≤ 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    region true e b (a+c+d) (b+c) (2*d) := by
  unfold region
  rw [← numeral_eq e]
  refine FiveCheck.four_offsets (fun r =>
    form true (1+(varB)) (varA+varC+varD) (1+(varB+varC)) (2*varD)
      (OfNat.ofNat r : Term)) (x:=(a,b,c,d)) he ⟨ha,hb,hc,hd⟩ ?_ ?_ ?_ ?_ <;>
    decide +kernel

end SixCheck

end Patterns.Weighted.AxisFlow
