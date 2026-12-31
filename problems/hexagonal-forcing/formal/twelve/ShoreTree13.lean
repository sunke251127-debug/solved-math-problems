import GableWay13
import GableDoors13

/-! Coverage and exact counts for the marked incidence tree numbered 13. -/
namespace Hex.Honey.Grow.ShoreTree13
open Saddle Saddle.Gauge Shores GableAtlas13
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 55000000
set_option maxRecDepth 30000

theorem cover : ∀ A, OfTree 13 A → Within stock A :=
  Books.Gable.covers13 (Grow.Gable.approved exact_entries) GableDoors13.turns

theorem amount : total (slots.map fun p => p.2.score)=⟨2038,0,0,0⟩ := by
  decide +kernel

theorem verified : Result (OfTree 13) stock ⟨2038,0,0,0⟩ := by
  rw [← amount]
  exact counts cover

theorem frequencies : Frequencies 13 ⟨2038,0,0,0⟩ := verified.count

end Hex.Honey.Grow.ShoreTree13
