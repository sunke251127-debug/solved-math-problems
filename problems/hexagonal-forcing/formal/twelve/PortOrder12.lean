import FarMenu
import SeatPairs

/-! Place a 35-cell arm first and a 44-cell arm second. Reversing an ordered pair of sockets is not an allowed identification. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {x y z w : Panel} {L R : List Panel} {g : Pose} {s : Seat}
variable {H : List Pt} {M : List Seat} {I : List (Seat × Seat)} {P : List Pose}
  {V Z Y : Stock}

def PortOrder (H : List Pt) (M : List Seat) (I : List (Seat × Seat)) (P : List Pose) :=
  ∀ s ∈ M, ∀ t ∈ M, s ≠ t →
    ∃ a ∈ I, ∃ g ∈ P, aligned H H g=true ∧ markFit a.1 s g=true ∧ markFit a.2 t g=true

def PathSeats (H : List Pt) (M : List Seat) (V Z : Stock) :=
  ∀ s ∈ M, ∀ t ∈ M, s ≠ t →
    ∃ u v g, markFit u s g=true ∧ markFit v t g=true ∧ aligned H H g=true ∧
      JoinsAt Z H u v addW V

theorem PortOrder.use (h : PortOrder H M I P)
    (q : ∀ a ∈ I, JoinsAt Z H a.1 a.2 addW V) : PathSeats H M V Z := by
  intro s i t j n
  obtain ⟨a,b,g,_,r,u,v⟩ := h _ i _ j n
  exact ⟨_,_,_,u,v,r,q _ b⟩

theorem PathSeats.raise (h : PathSeats H M V Z)
    (v : ∀ E ∈ Z, E ∈ Y) : PathSeats H M V Y := by
  intro s i t j n
  obtain ⟨u,w,g,p,q,r,o⟩ := h _ i _ j n
  exact ⟨_,_,_,p,q,r,o.mono v⟩

end Hex.Honey.Grow
