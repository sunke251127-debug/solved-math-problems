import BookMenu

/-! A list displaying every record once consists of pairwise incongruent graphs. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open World PointGroup Census16
open scoped Classical
variable {A B : Finset Pt} {x y : Frame} {u v : Label} {D : World} {i j : D.Area}

def Presents (r : Record) (L : List Pt) := Describes L.toFinset r

variable {P : List Record} {X : List (List Pt)}

theorem lookup_left (w : List.Forall₂ Presents P X) {x : Record} (l : x ∈ P) :
    ∃ L ∈ X, Describes L.toFinset x := by
  induction w with
  | nil => simp at l
  | @cons p L ps ls v _ ih =>
    rcases List.mem_cons.mp l with rfl|l
    · exact ⟨_,List.mem_cons_self ..,v⟩
    obtain ⟨K,z,k⟩ := ih l
    exact ⟨_,List.mem_cons_of_mem _ z,k⟩

theorem lookup_right (w : List.Forall₂ Presents P X) {L : List Pt} (l : L ∈ X) :
    ∃ x ∈ P, Describes L.toFinset x := by
  induction w with
  | nil => simp at l
  | @cons p U ps ls v _ ih =>
    rcases List.mem_cons.mp l with rfl|l
    · exact ⟨_,List.mem_cons_self ..,v⟩
    obtain ⟨x,z,k⟩ := ih l
    exact ⟨_,List.mem_cons_of_mem _ z,k⟩

theorem separated_lists (w : List.Forall₂ Presents P X) (h : P.Nodup) :
    X.Pairwise (fun L M => ¬Congruent L.toFinset M.toFinset) := by
  induction w with
  | nil => exact .nil
  | @cons p U ps ls v y ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    refine List.pairwise_cons.mpr ⟨?_,ih b⟩
    intro M m e
    obtain ⟨x,u,o⟩ := lookup_right y m
    have z := same_book v o e
    exact a (z.symm ▸ u)


theorem exact_records (v : List.Forall₂ Presents bookPairs X) {r : Record} :
    (∃ A, Describes A r) ↔ r ∈ bookPairs := by
  refine ⟨fun ⟨_,z⟩ => in_book z,fun m => ?_⟩
  obtain ⟨_,_,y⟩ := lookup_left v m
  exact ⟨_,y⟩

theorem unrestricted (v : List.Forall₂ Presents bookPairs X) (m : x ∈ shelf) :
    ∃ A, Exhibits A x ∧ Asymmetric A := by
  obtain ⟨A,z⟩ := (exact_records v).mpr ((options_ten (u:=plain) m).mpr (.inl rfl))
  have n : 0<A.card := by rw [z.1.1.2.2.2,formula];decide
  exact ⟨_,z.1,(asymmetric_iff n).mp z.2.1.1⟩

end Hex.Honey.Books
