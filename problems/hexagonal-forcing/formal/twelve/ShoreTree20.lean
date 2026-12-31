import GableWay20
import GableDoors20

/-! Coverage and exact counts for the marked incidence tree numbered 20. -/
namespace Hex.Honey.Grow.ShoreTree20
open Saddle Saddle.Gauge Shores GableAtlas20
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 55000000
set_option maxRecDepth 30000

theorem cover : ∀ A, OfTree 20 A → Within stock A :=
  Books.Gable.covers20 (Grow.Gable.approved exact_entries) GableDoors20.turns

theorem amount : total (slots.map fun p => p.2.score)=⟨42090,0,0,0⟩ := by
  decide +kernel

theorem verified : Result (OfTree 20) stock ⟨42090,0,0,0⟩ := by
  rw [← amount]
  exact counts cover

theorem frequencies : Frequencies 20 ⟨42090,0,0,0⟩ := verified.count

end Hex.Honey.Grow.ShoreTree20
