import GroveCounts

/-! Enumeration of rooted forest codes at N = 16. Only an upper bound until the lattice witnesses are supplied. -/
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

theorem catalogue16 : (catalogue 16).length=79 := by decide +kernel

theorem bound66 : (census 16).card≤79 := (census_bound _).trans_eq catalogue16

end Forests
end Hex.Honey
