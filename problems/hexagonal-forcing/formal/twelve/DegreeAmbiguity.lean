import TreeRecovery
import OddBooks

/-! Exactly three unordered pairs of frames agree on sizes and degrees. The adjacency bit separates each pair. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 7300000
open World PointGroup Census16
variable {A B : Finset Pt} {x y : Frame} {u v : Label} {D : World} {i j : D.Area}
variable {x y : Frame}
abbrev plainKey (x : Frame) := (key x).1

def ambiguities : List (Frame × Frame) :=
  [(sheet 7,sheet 8),(sheet 22,sheet 25),(sheet 23,sheet 24)]

def caseCheck (x y : Frame) :=
  (x≠y ∧ plainKey x=plainKey y ↔
      (x,y) ∈ ambiguities ∨ (y,x) ∈ ambiguities)

instance caseChecked (x y : Frame) : Decidable (caseCheck x y) := by
  unfold caseCheck
  infer_instance

theorem three_doubles : ∀ x ∈ shelf, ∀ y ∈ shelf,
    (x≠y ∧ plainKey x=plainKey y ↔
      (x,y) ∈ ambiguities ∨ (y,x) ∈ ambiguities) := by
  change ∀ x ∈ shelf, ∀ y ∈ shelf, caseCheck x y
  decide +kernel

theorem twenty_nine : (shelf.map plainKey).toFinset.card=29 := by
  decide +kernel

theorem cannot_forget : ∃ x ∈ shelf, ∃ y ∈ shelf, x≠y ∧ plainKey x=plainKey y :=
  ⟨sheet 7,by decide +kernel,sheet 8,by decide +kernel,by decide +kernel⟩

end Hex.Honey.Books
