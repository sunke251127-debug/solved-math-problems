import QuarticProof
import MatchedCharts

/-! A small local test for ten-port patches. The core and the whole patch must both have a reflection. The colour count is a third independent test. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow
variable {B : List Pt} {U : List Seat}

def ReflectRow (B : List Pt) (U : List Seat) :=
  let T := (Seat.model B U).toFinset
  Hexagonal T → HasPerfect T → ParityMotion true T T → (Seat.part U).card=5

def ReflectCore (B : List Pt) :=
  ParityMotion true B.toFinset B.toFinset →
  ∃ L x y, Seat.check 10 B L x y=true ∧ ReflectRow B (Lanes.lane 0 0 L) ∧
    ReflectRow B (Lanes.lane 0 1 L) ∧ ReflectRow B (Lanes.lane 1 0 L)

theorem obstruction {L : List Pt} (h : L.Nodup)
    (w : Quartic.hand (Quartic.value (Quartic.read L))≠0) :
    ¬ParityMotion true L.toFinset L.toFinset := by
  rw [Quartic.exact_moment h] at w
  exact fun y => w y.zero_of_flip

theorem blocked_core (h : B.Nodup) (w : Quartic.hand (Quartic.value (Quartic.read B))≠0) :
    ReflectCore B := fun m => (obstruction h w m).elim

theorem blocked_row (h : (Seat.model B U).Nodup)
    (w : Quartic.hand (Quartic.value (Quartic.read (Seat.model B U)))≠0) :
    ReflectRow B U := fun _ _ m => (obstruction h w m).elim

theorem wrong_tint (v : Seat.evenTest (Seat.model B U)=false) :
    ReflectRow B U := by
  intro h p _
  obtain ⟨_,x,_⟩ := Matched.bad (T:=[]) v h p
  contradiction

end Grow

end Hex.Honey
