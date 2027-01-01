import GroveCounts

/-! Enumeration of rooted forest codes at N = 13. Only an upper bound until the lattice witnesses are supplied. -/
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
set_option maxRecDepth 8000

theorem catalogue13 : (catalogue 13).length=28 := by decide +kernel

theorem bound54 : (census 13).card≤28 := (census_bound _).trans_eq catalogue13

end Forests
end Hex.Honey
