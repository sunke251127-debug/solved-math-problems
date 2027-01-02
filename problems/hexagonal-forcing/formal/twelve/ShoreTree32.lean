import GableWay32
import GableDoors32

/-! Coverage and exact counts for the marked incidence tree numbered 32. -/
namespace Hex.Honey.Grow.ShoreTree32
open Saddle Saddle.Gauge Shores GableAtlas32
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 55000000
set_option maxRecDepth 30000

theorem cover : ∀ A, OfTree 32 A → Within stock A :=
  Books.Gable.covers32 (Grow.Gable.approved exact_entries) GableDoors32.turns

theorem amount : total (slots.map fun p => p.2.score)=⟨12370,0,0,0⟩ := by
  decide +kernel

theorem verified : Result (OfTree 32) stock ⟨12370,0,0,0⟩ := by
  rw [← amount]
  exact counts cover

theorem frequencies : Frequencies 32 ⟨12370,0,0,0⟩ := verified.count

end Hex.Honey.Grow.ShoreTree32
