import HalfEdges

/-! Each half-turn fixes at most one cell and at most one honeycomb edge. A fixed edge separates a pair of cells exchanged by the rotation. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace IsHalfTurn
variable {p q : Pt} {u v : V} {e : Seg} {i : I}

theorem fixed_cell_unique (h : IsHalfTurn g) (x : g.map p=p) (y : g.map q=q) : p=q := by
  rw [h.point] at x y
  simp [Prod.ext_iff] at x y ⊢
  omega

theorem side_law (m : e ∈ edges A) : e.2=e.1 ∨
    e.2=e.1+(-1,1) ∨ e.2=e.1+(0,1) := by
  obtain ⟨p,n,t⟩ := mem_edges.mp m
  obtain ⟨i,rfl⟩ := mem_sides.mp t
  have a : ∀ i : I, (delta i).2=(delta i).1 ∨ (delta i).2=(delta i).1+(-1,1) ∨
      (delta i).2=(delta i).1+(0,1) := by decide +kernel
  unfold side shifted
  simp only [add_assoc]
  rcases a i with y|y|y <;> simp only [y,or_true,true_or]

theorem fixed_edge_unique {f : Seg} (m : e ∈ edges A) (n : f ∈ edges A)
    (r : twinEdge g e=e) (s : twinEdge g f=f) : e=f := by
  have x := side_law m
  have y := side_law n
  simp [twinEdge,Prod.ext_iff] at x y r s ⊢
  omega

theorem cell_iff (h : IsHalfTurn g) (w : A=A.image g.map) :
    (∃ p ∈ A, g.map p=p) ↔ A.card%2=1 := by
  constructor
  · rintro ⟨p,m,d⟩
    have v : 2 ∣ (A.erase p).card := by
      refine paired_card h.twice ?_ ?_
      · intro q u
        obtain ⟨a,b⟩ := mem_erase.mp u
        rw [g.action]
        exact mem_erase.mpr ⟨fun t => a (g.injective (t.trans d.symm)),moved_cell w b⟩
      intro q u
      rw [g.action]
      exact fun t => (mem_erase.mp u).1 (h.fixed_cell_unique t d)
    rw [card_erase_of_mem m] at v
    have := card_pos.mpr (show A.Nonempty from ⟨p,m⟩)
    omega
  intro n
  by_contra! t
  have d : 2 ∣ A.card := by
    apply paired_card h.twice
    · intro q v
      rw [g.action]
      exact moved_cell w v
    intro q v
    rw [g.action]
    exact t q v
  omega

theorem edge_iff (h : IsHalfTurn g) (w : A=A.image g.map) (a : Flat A) :
    (∃ e ∈ edges A, twinEdge g e=e) ↔ A.card%2=0 := by
  have z := h.vertices_even w
  have q := a.euler
  constructor
  · rintro ⟨e,m,d⟩
    have v : 2 ∣ ((edges A).erase e).card := by
      refine paired_card (edge_twice g) ?_ ?_
      · intro f u
        obtain ⟨l,b⟩ := mem_erase.mp u
        exact mem_erase.mpr ⟨fun t => l ((edge_twice g).injective (t.trans d.symm)),
          h.moved_side w b⟩
      intro f u t
      exact (mem_erase.mp u).1 (fixed_edge_unique (mem_erase.mp u).2 m t d)
    rw [card_erase_of_mem m] at v
    have := card_pos.mpr (show (edges A).Nonempty from ⟨e,m⟩)
    omega
  intro n
  by_contra! t
  have u := paired_card (edge_twice g) (fun _ => h.moved_side w) t
  omega

end IsHalfTurn

end Hex.Honey
