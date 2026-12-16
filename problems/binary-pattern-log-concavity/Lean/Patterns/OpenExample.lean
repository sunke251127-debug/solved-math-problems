import Patterns.OpenSweep

/-! An instance where rounding the leading continuous optimizer to the
nearest integer gives the wrong extra length. -/

namespace Patterns.Weighted.LongRow

set_option maxHeartbeats 4500000 in
private theorem three_thousand : sweep 3000 6 12 2 = true := by
  decide +kernel

theorem rounding_example (v w : Family) (hv : v.a+v.b=6)
    (hp : 2 ≤ w.a+w.b) (hneq : w.a+w.b ≠ 6)
    (vb : v.base=true) (vs : v.start=true) (vz : v.z=1)
    (wb : w.base=true) (ws : w.start=true) (wz : w.z=1) :
    13^5 < 2^5*(4*3000) ∧ 2^5*(4*3000) < 14^5 ∧ v.gap false 3000 2 < w.gap false 3000 2 := by
  exact ⟨by decide,by decide,sweep_strict 3000 6 12 (by decide) (by decide)
    (by decide) three_thousand v w hv (by decide) hp hneq vb vs vz wb ws wz⟩

end Patterns.Weighted.LongRow
