import InteriorLabel

/-! A quotient certificate can prove that a cell belongs to a terminal room. Only the six corner labels and one row of the order matrix are needed. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Grow Frontier
open scoped Classical
variable {m n : ℕ} {D : World} {R : Matrix m} {L : List Pt}
variable {u v : V} {p : Pt} {f : V → Fin m}

theorem terminal_vertex (C : Coding D.A (Fin m) R.rel) (l : R.legal)
    (h : u ∈ D.U) (z : R.down (C.label u)=0 ∨ R.up (C.label u)=0) :
    D.Ends (D.lab u) := by
  rcases z with a|a
  · left
    intro i w
    obtain ⟨v,k,y,_⟩ := D.coding.both i true
    change D.lab v=i at y
    subst i
    rcases D.coding.reorder C k h w with e|e
    · exact C.relabel D.coding k h e
    rw [Matrix.strict,(l.2 _ _).1,a] at e
    simp at e
  right
  intro i w
  obtain ⟨v,k,y,_⟩ := D.coding.both i true
  change D.lab v=i at y
  subst i
  rcases D.coding.reorder C h k w with e|e
  · exact C.relabel D.coding k h e.symm
  rw [Matrix.strict,a] at e
  simp at e

def ClosedCell (R : Matrix m) (f : V → Fin m) (p : Pt) :=
  (∀ i : I, f (Honey.corner p i)=f (Honey.corner p 0)) ∧
    (R.down (f (Honey.corner p 0))=0 ∨ R.up (f (Honey.corner p 0))=0)

instance instClosed (R : Matrix m) (f : V → Fin m) (p : Pt) :
    Decidable (ClosedCell R f p) := by
  unfold ClosedCell
  infer_instance

theorem locked_cell (C : Coding D.A (Fin m) R.rel) (l : R.legal)
    (a : p ∈ D.A) (z : ClosedCell R C.label p) : p ∈ D.terminals.all := by
  have h := terminal_vertex C l (has_vertex a 0) z.2
  let t : D.Gate := ⟨_,D.inTops.mpr h⟩
  refine D.terminals.at_all.mpr ⟨t,D.inRoom.mpr ⟨a,?_⟩⟩
  intro v m
  obtain ⟨i,rfl⟩ := mem_corners.mp m
  exact D.labelled.mpr ⟨has_vertex a i,C.relabel D.coding (has_vertex a i)
    (has_vertex a 0) (z.1 i)⟩

end Hex.Honey.Books
