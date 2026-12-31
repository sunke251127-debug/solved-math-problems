import FixedMiddle
import Exact

/-! Euler parity locates the rotation centre in every hexagonal disk. A half-turn fixes either a unique cell or a unique shared edge, and the residue of k decides which on an optimum. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace IsHalfTurn
variable {p q : Pt} {u v : V} {e : Seg} {i : I}

theorem contact_iff (h : IsHalfTurn g) (w : A=A.image g.map) (a : Flat A) :
    (∃ p ∈ A, g.map p ∈ A ∧ Adj p (g.map p)) ↔ A.card%2=0 := by
  rw [← h.edge_iff w a]
  constructor
  · rintro ⟨p,m,_,i,t⟩
    exact ⟨_,has_edge m i,(h.edge_fixed p i).mpr t.symm⟩
  rintro ⟨e,m,v⟩
  obtain ⟨p,y,t⟩ := mem_edges.mp m
  obtain ⟨i,rfl⟩ := mem_sides.mp t
  exact ⟨p,y,moved_cell w y,i,((h.edge_fixed p i).mp v).symm⟩

theorem centre_kind (h : IsHalfTurn g) (w : A=A.image g.map) (a : Flat A) :
    ((∃! p, p ∈ A ∧ g.map p=p) ↔ A.card%2=1) ∧
    ((∃! e, e ∈ edges A ∧ twinEdge g e=e) ↔ A.card%2=0) := by
  constructor
  · rw [← h.cell_iff w]
    constructor
    · rintro ⟨p,⟨m,d⟩,_⟩
      exact ⟨p,m,d⟩
    rintro ⟨p,m,d⟩
    exact ⟨p,⟨m,d⟩,fun _ u => h.fixed_cell_unique u.2 d⟩
  rw [← h.edge_iff w a]
  constructor
  · rintro ⟨e,⟨m,d⟩,_⟩
    exact ⟨e,m,d⟩
  rintro ⟨e,m,d⟩
  exact ⟨e,⟨m,d⟩,fun _ u => fixed_edge_unique u.1 m u.2 d⟩

def FaceOrder (k : ℕ) := k=2 ∨ k%8=1 ∨ k%8=4 ∨ k%8=6 ∨ k%8=7

theorem odd_size (l : 1≤k) : H k%2=1 ↔ FaceOrder k := by
  rcases show k=1 ∨ k=2 ∨ 3≤k by omega with rfl|rfl|z
  · rw [main_result.1];unfold FaceOrder;decide
  · rw [main_result.2.1];unfold FaceOrder;decide
  rw [(main_result.2.2 k z).1]
  unfold FaceOrder
  have m : k%8=0 ∨ k%8=1 ∨ k%8=2 ∨ k%8=3 ∨ k%8=4 ∨ k%8=5 ∨ k%8=6 ∨ k%8=7 := by omega
  rcases m with h|h|h|h|h|h|h|h <;> omega

theorem centre_orders (h : IsHalfTurn g) (w : A=A.image g.map)
    (l : 1≤k) (a : Optimal A k) :
    ((∃! p, p ∈ A ∧ g.map p=p) ↔ FaceOrder k) ∧
    ((∃! e, e ∈ edges A ∧ twinEdge g e=e) ↔ ¬FaceOrder k) ∧
    ((∃ p ∈ A, g.map p ∈ A ∧ Adj p (g.map p)) ↔ ¬FaceOrder k) := by
  have f : Flat A := flat_iff_holeFree.mpr a.1
  have m := h.centre_kind w f
  rw [m.1,m.2,h.contact_iff w f,a.2.2.2,← odd_size l]
  omega

end IsHalfTurn

end Hex.Honey
