import PathCode12
import ForkCovers

/-! At a two-socket internal tile attach one terminal leaf, then keep both orderings of the free pair. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {x y z w : Panel} {L R : List Panel} {g : Pose} {s : Seat}
variable {S W : Stock} {u : Seat} {H : List Pt}

def fringeTest (S : Stock) (H : List Pt) (u s : Seat) (g h : Pose) (X : List Pt) : SpurMark → Bool
  | .block i j => bump (without H (Seat.cap s)) (turned s X) i j
  | .keep i j =>
    match S[i]?,S[j]? with
    | some L,some K =>
      fitsTest (H++turned s X) u L g false &&
      fitsTest (H++turned s X) u K h true
    | _,_ => false

def PathFringe (H : List Pt) (u s : Seat) (S W : Stock) : Prop :=
  ∀ X ∈ W, Apart (H.toFinset \ (Seat.cap s).toFinset) (turned s X).toFinset →
    Posed S (H++turned s X).toFinset u.1 (Seat.cap u).toFinset

theorem on_fringe (g h : Pose) (K : List SpurMark)
    (z : review (fringeTest S H u s g h) W K=true) : PathFringe H u s S W := by
  intro X m a
  obtain ⟨q,v⟩ := reviewed z m
  cases q with
  | block i j =>
    rw [← without_set] at a
    exact (bumped (X:=without H (Seat.cap s)) (Y:=turned s X) (i:=i) (j:=j) v a).elim
  | keep i j =>
    simp only [fringeTest] at v
    split at v
    next L K x y =>
      exact fits_two x y g h (Bool.and_eq_true_iff.mp v).1 (Bool.and_eq_true_iff.mp v).2
    contradiction


def PortPairs (H : List Pt) (L : List (Seat × Seat)) (S : Stock) :=
  ∀ p ∈ L, PathFringe H p.1 p.2 S add6 ∧ PathFringe H p.2 p.1 S add6

theorem empty_fringe (r : Accepts H s W []) : PathFringe H u s S W := by
  intro Y i h
  obtain ⟨_,m,_⟩ := r _ i h
  contradiction

end Hex.Honey.Grow
