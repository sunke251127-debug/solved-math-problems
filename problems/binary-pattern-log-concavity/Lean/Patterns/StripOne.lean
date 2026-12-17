import Patterns.StripCheck

/-! Residual certificates at shortest delay 1. Split the work by
width to bound the size of each kernel reduction. -/

noncomputable section
namespace Patterns.Weighted.Strip.Cert
open Finset LongRow

private theorem at3 : block 3 1 1 2=true := by decide +kernel

private theorem at4 : block 4 1 1 2=true := by decide +kernel

private theorem at5 : block 5 1 1 2=true := by decide +kernel

private theorem at6 : block 6 1 1 2=true := by decide +kernel

private theorem at7 : block 7 1 1 2=true := by decide +kernel

private theorem at8 : block 8 1 1 2=true := by decide +kernel

private theorem at9 : block 9 1 1 2=true := by decide +kernel

private theorem at10 : block 10 1 1 2=true := by decide +kernel

private theorem at11 : block 11 1 1 2=true := by decide +kernel

private theorem at12 : block 12 1 1 2=true := by decide +kernel

private theorem at13 : block 13 1 1 2=true := by decide +kernel

private theorem at14 : block 14 1 1 2=true := by decide +kernel

private theorem at15 : block 15 1 1 2=true := by decide +kernel

private theorem at16 : block 16 1 1 2=true := by decide +kernel

private theorem at17 : block 17 1 1 2=true := by decide +kernel

private theorem at18 : block 18 1 1 2=true := by decide +kernel

private theorem at19 : block 19 1 1 2=true := by decide +kernel

theorem first (p : ℕ) (hp : 3 ≤ p) (ht : p ≤ 19) :
    block p 1 1 2=true := by
  interval_cases p
  · exact at3
  · exact at4
  · exact at5
  · exact at6
  · exact at7
  · exact at8
  · exact at9
  · exact at10
  · exact at11
  · exact at12
  · exact at13
  · exact at14
  · exact at15
  · exact at16
  · exact at17
  · exact at18
  · exact at19

end Patterns.Weighted.Strip.Cert
