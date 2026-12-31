import GablePlace
import GableList
import PierVoid

/-! Exclude a chart with nonempty but incompatible menus. The smaller pair of lists only has to cover all locally admissible placements. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Gable

theorem impossible {L M : List Panel} {s t : Seat} {W V Z : Stock} {D : List Pt}
    (l : Accepts D s W L) (r : Accepts D t V M)
    (q : ∀ x ∈ L, ∀ y ∈ M, ¬ Apart x.cells.toFinset y.cells.toFinset) :
    JoinsAt Z D s t W V := by
  intro X i a Y j b w
  obtain ⟨x,h,e⟩ := l _ i a
  obtain ⟨y,u,v⟩ := r _ j b
  exact (q x h y u (by rw [e,v];exact w)).elim

theorem approved {n m a : ℕ} {Z W : Stock} {U : List Saddle.Gauge.Gable.Packet}
    (q : ∀ p ∈ U, Saddle.Gauge.Gable.Certified (Saddle.Gauge.OfTree a) n m Z W p) :
    Approved (Saddle.Gauge.Gable.contents U) := by
  intro E m
  obtain ⟨p,i,b⟩ := List.mem_flatMap.mp m
  exact ((q p i).holds E b).1

end Grow.Gable
end Hex.Honey
