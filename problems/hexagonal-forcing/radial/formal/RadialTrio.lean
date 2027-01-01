import RadialReport
import SoleCensus

/-! Pass between ordered arithmetic expressions and multisets of three measured sides. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
open Shores.Delta
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)} {h i j x y z u v w k n : ℕ} {D E : World}
open Shores.Single
variable {X : Multiset ℕ}

theorem trio_sum (a b c : ℕ) : ({a,b,c} : Multiset ℕ)={a}+{b}+{c} := by
  rw [add_assoc]
  rfl

end Radial
end Hex.Honey
