import DeltaBook

/-! All smaller positive orders have unique recovery, even when the perfect matchings chosen for the two computations are unrelated. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
open Harbors Grow.Rooms World Hex.Frontier
variable {A B : Finset Pt} {k : ℕ} {R : List Ticket} {r s : Ticket} {D : World} {t : D.Gate}
def Ambiguous (k : ℕ) :=
  ∃ D E : World, Optimal D.A k ∧ Optimal E.A k ∧ SameSizes D E ∧ D.forkSizes≠E.forkSizes

theorem least_possible (d : 1≤k) (p : Ambiguous k) : 38≤k := by
  obtain ⟨D,E,a,b,g,w⟩ := p
  by_contra! h
  apply w
  by_cases n : 3≤k
  · exact g.signature a b n n (fun _ => .inl h)
  rw [World.forkSizes,World.forkSizes,(D.low_forks a d (by omega)).1,(E.low_forks b d (by omega)).1]
  rfl

end Shores.Delta
end Hex.Honey
