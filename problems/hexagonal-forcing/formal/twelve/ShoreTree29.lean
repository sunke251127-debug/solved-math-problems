import GableWay29
import GableDoors29

/-! Coverage and exact counts for the marked incidence tree numbered 29. -/
namespace Hex.Honey.Grow.ShoreTree29
open Saddle Saddle.Gauge Shores GableAtlas29
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 55000000
set_option maxRecDepth 30000

theorem cover : ∀ A, OfTree 29 A → Within stock A :=
  Books.Gable.covers29 (Grow.Gable.approved exact_entries) GableDoors29.turns

theorem amount : total (slots.map fun p => p.2.score)=⟨25371,0,0,0⟩ := by
  decide +kernel

theorem verified : Result (OfTree 29) stock ⟨25371,0,0,0⟩ := by
  rw [← amount]
  exact counts cover

theorem frequencies : Frequencies 29 ⟨25371,0,0,0⟩ := verified.count

end Hex.Honey.Grow.ShoreTree29
