import Patterns.StripCheck

/-! Residual certificates at shortest delay 2. Split the work by
width to bound the size of each kernel reduction. -/

noncomputable section
namespace Patterns.Weighted.Strip.Cert
open Finset LongRow

set_option maxHeartbeats 2000000 in
private theorem at3 (e s : ℕ) (he : e ≤ 1) (hl : 2 ≤ s) (hu : s ≤ 3) :
    block 3 e 2 s=true := by
  interval_cases e <;> interval_cases s <;> decide +kernel

set_option maxHeartbeats 2000000 in
private theorem at4 (e s : ℕ) (he : e ≤ 1) (hl : 2 ≤ s) (hu : s ≤ 3) :
    block 4 e 2 s=true := by
  interval_cases e <;> interval_cases s <;> decide +kernel

set_option maxHeartbeats 2000000 in
private theorem at5 (e s : ℕ) (he : e ≤ 1) (hl : 2 ≤ s) (hu : s ≤ 3) :
    block 5 e 2 s=true := by
  interval_cases e <;> interval_cases s <;> decide +kernel

theorem second (p e s : ℕ) (hp : 3 ≤ p) (ht : p ≤ 5)
    (he : e ≤ 1) (hl : 2 ≤ s) (hu : s ≤ 3) :
    block p e 2 s=true := by
  interval_cases p
  · exact at3 e s he hl hu
  · exact at4 e s he hl hu
  · exact at5 e s he hl hu

end Patterns.Weighted.Strip.Cert
