import SpurFit
import Tails6

/-! Check both attachments at once and retain both orientations
at the third contact. No traversal of the large systems is needed. -/
namespace Hex.Honey.Grow
open Finset
set_option autoImplicit false
variable {S : Stock} {L R : List Panel} {x y : Panel}

def forkTest (S : Stock) (x : Panel) (g h : Pose) (y : Panel) : SpurMark → Bool
  | .block i j => bump x.cells y.cells i j
  | .keep i j =>
    match S[i]?,S[j]? with
    | some A,some B =>
      fitsTest (hubCells++x.cells++y.cells) postA A g false &&
      fitsTest (hubCells++x.cells++y.cells) postA B h true
    | _,_ => false

def ForkRow (S : Stock) (x : Panel) (R : List Panel) : Prop :=
  ∀ y ∈ R, Apart x.cells.toFinset y.cells.toFinset →
    Posed S (hubCells++x.cells++y.cells).toFinset postA.1 (Seat.cap postA).toFinset

theorem fork_row (g h : Pose) (K : List SpurMark)
    (z : review (forkTest S x g h) R K=true) : ForkRow S x R := by
  intro y m a
  obtain ⟨q,v⟩ := reviewed z m
  cases q with
  | block i j =>
    exact (bumped (X:=x.cells) (Y:=y.cells) (i:=i) (j:=j) v a).elim
  | keep i j =>
    simp only [forkTest] at v
    split at v
    next A B k l =>
      exact fits_two k l g h (Bool.and_eq_true_iff.mp v).1 (Bool.and_eq_true_iff.mp v).2
    contradiction

structure ForkMenu (S : Stock) : Prop where
  checked : ∃ (L R : List Panel), Accepts hubCells postB add6 L ∧
    Accepts hubCells postC add6 R ∧ ∀ x ∈ L, ForkRow S x R

end Hex.Honey.Grow
