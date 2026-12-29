import ReflectLane

/-! A small local test for eight-port patches. The core and the whole patch must both have a reflection. The colour count is a third independent test. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow
variable {B : List Pt} {U : List Seat}

def EvenRim (B : List Pt) (U : List Seat) :=
  let T := (Seat.model B U).toFinset
  Hexagonal T → HasPerfect T → ParityMotion true T T → (Seat.part U).card=4

def EvenCore (B : List Pt) :=
  ParityMotion true B.toFinset B.toFinset →
  ∃ L x y, Seat.check 8 B L x y=true ∧ EvenRim B (Lanes.lane 0 0 L) ∧
    EvenRim B (Lanes.lane 0 1 L) ∧ EvenRim B (Lanes.lane 1 0 L)

theorem oct_blocked (h : B.Nodup) (w : Quartic.hand (Quartic.value (Quartic.read B))≠0) :
    EvenCore B := fun m => (obstruction h w m).elim

theorem oct_row (h : (Seat.model B U).Nodup)
    (w : Quartic.hand (Quartic.value (Quartic.read (Seat.model B U)))≠0) :
    EvenRim B U := fun _ _ m => (obstruction h w m).elim

theorem oct_tint (v : Seat.evenTest (Seat.model B U)=false) :
    EvenRim B U := by
  intro h p _
  obtain ⟨_,x,_⟩ := Matched.bad (T:=[]) v h p
  contradiction

end Grow

end Hex.Honey
