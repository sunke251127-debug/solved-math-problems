import GableWay27
import GableDoors27

/-! Coverage and exact counts for the marked incidence tree numbered 27. -/
namespace Hex.Honey.Grow.ShoreTree27
open Saddle Saddle.Gauge Shores GableAtlas27
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 55000000
set_option maxRecDepth 30000

theorem cover : ∀ A, OfTree 27 A → Within stock A :=
  Books.Gable.covers27 (Grow.Gable.approved exact_entries) GableDoors27.turns

theorem amount : total (slots.map fun p => p.2.score)=⟨75310,0,0,0⟩ := by
  decide +kernel

theorem verified : Result (OfTree 27) stock ⟨75310,0,0,0⟩ := by
  rw [← amount]
  exact counts cover

theorem frequencies : Frequencies 27 ⟨75310,0,0,0⟩ := verified.count

end Hex.Honey.Grow.ShoreTree27
