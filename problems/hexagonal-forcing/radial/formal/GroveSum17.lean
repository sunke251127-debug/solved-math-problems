import GroveCounts

/-! Enumeration of rooted forest codes at N = 17. Only an upper bound until the lattice witnesses are supplied. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
variable {U L : Multiset ℕ} {K : Rows} {j : ℕ}
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

theorem catalogue17 : (catalogue 17).length=430 := by decide +kernel

theorem bound70 : (census 17).card≤430 := (census_bound _).trans_eq catalogue17

end Forests
end Hex.Honey
