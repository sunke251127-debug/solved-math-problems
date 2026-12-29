import HubShapes
import PanelRows

/-! Reject a wing by a contact witness or reorient the retained
hub and wing in both possible ways at the free socket. -/
namespace Hex.Honey.Grow
open Finset
set_option autoImplicit false
variable {S W : Stock} {s : Seat} {g h : Pose}

inductive SpurMark
  | block (i j : ℕ)
  | keep (i j : ℕ)

def spurTest (S : Stock) (s : Seat) (g h : Pose) (X : List Pt) : SpurMark → Bool
  | .block i j => bump (without hubCells (Seat.cap s)) (turned s X) i j
  | .keep i j =>
    match S[i]?,S[j]? with
    | some L,some K =>
      fitsTest (hubCells++turned s X) postA L g false &&
      fitsTest (hubCells++turned s X) postA K h true
    | _,_ => false

def SpurList (S W : Stock) (s : Seat) : Prop :=
  ∀ X ∈ W, Apart (hubCells.toFinset \ (Seat.cap s).toFinset) (turned s X).toFinset →
    Posed S (hubCells++turned s X).toFinset postA.1 (Seat.cap postA).toFinset

theorem spur_list (g h : Pose) (K : List SpurMark)
    (z : review (spurTest S s g h) W K=true) : SpurList S W s := by
  intro X m a
  obtain ⟨q,v⟩ := reviewed z m
  cases q with
  | block i j =>
    rw [← without_set] at a
    exact (bumped (X:=without hubCells (Seat.cap s)) (Y:=turned s X) (i:=i) (j:=j) v a).elim
  | keep i j =>
    simp only [spurTest] at v
    split at v
    next L K x y =>
      exact fits_two x y g h (Bool.and_eq_true_iff.mp v).1 (Bool.and_eq_true_iff.mp v).2
    contradiction

end Hex.Honey.Grow
