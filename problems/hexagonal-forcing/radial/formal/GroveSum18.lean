import GroveCounts

/-! Enumeration of rooted forest codes at N = 18. Only an upper bound until the lattice witnesses are supplied. -/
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

theorem catalogue18 : (catalogue 18).length=372 := by decide +kernel

theorem bound74 : (census 18).card≤372 := (census_bound _).trans_eq catalogue18

end Forests
end Hex.Honey
