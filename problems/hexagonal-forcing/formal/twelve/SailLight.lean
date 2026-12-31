import SailLedger

/-! Combine the individual fourth-moment witnesses without unfolding any configuration list. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

def Gleam (V : List Page) (J : List ℤ) : Prop := ((V.map Page.base).map luminosity)=J

theorem Gleam.empty : Gleam [] [] := rfl

theorem Gleam.union {V U : List Page} {L M : List ℤ}
    (a : Gleam V L) (b : Gleam U M) : Gleam (V++U) (L++M) := by
  unfold Gleam at *
  rw [List.map_append,List.map_append,a,b]

theorem Gleam.simple {V : List Page} {L : List ℤ} (a : Gleam V L) (m : L.Nodup) :
    ((V.map Page.base).map luminosity).Nodup := by
  rw [show _=L from a]
  exact m

end Grow.Saddle.Gauge

end Hex.Honey
