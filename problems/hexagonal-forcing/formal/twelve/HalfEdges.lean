import AxisMotion
import PairParity

/-! A half-turn permutes the vertices without fixed points. It permutes honeycomb edges by interchanging their endpoints. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace IsHalfTurn
variable {p q : Pt} {u v : V} {e : Seg} {i : I}

def twinEdge (g : Pose) (e : Seg) : Seg :=
  (g.center-(1,0)-e.2,g.center-(1,0)-e.1)

def twinVertex (g : Pose) (u : V) : V := (!u.1,g.center-(1,0)-u.2)

theorem edge_twice (g : Pose) : Function.Involutive (twinEdge g) := by
  intro e
  simp [twinEdge]

theorem vertex_twice (g : Pose) : Function.Involutive (twinVertex g) := by
  intro x
  simp [twinVertex]

theorem vertex_new (g : Pose) (u : V) : twinVertex g u≠u := by
  rintro h
  have y := congrArg Prod.fst h
  cases u with
  | mk b x => cases b <;> contradiction

theorem side_target (h : IsHalfTurn g) (p : Pt) (i : I) :
    twinEdge g (side p i)=side (g.map p) (i+3) := by
  have y : ∀ i : I, delta (i+3)=(-(1,0)-(delta i).2,-(1,0)-(delta i).1) := by
    decide +kernel
  rw [h.point]
  simp [twinEdge,side,shifted,y,Prod.ext_iff]
  omega

theorem moved_cell (w : A=A.image g.map) (m : p ∈ A) : g.map p ∈ A := by
  rw [w]
  exact mem_image_of_mem _ m

theorem moved_side (h : IsHalfTurn g) (w : A=A.image g.map)
    (m : e ∈ edges A) : twinEdge g e ∈ edges A := by
  obtain ⟨p,n,t⟩ := mem_edges.mp m
  obtain ⟨i,rfl⟩ := mem_sides.mp t
  rw [h.side_target]
  exact has_edge (moved_cell w n) _

theorem moved_vertex (h : IsHalfTurn g) (w : A=A.image g.map)
    (m : u ∈ verts A) : twinVertex g u ∈ verts A := by
  obtain ⟨e,n,t⟩ := (v_iff A u).mp m
  have y := edges_ends (h.moved_side w n)
  rcases t with rfl|rfl
  · exact y.2
  exact y.1

theorem vertices_even (h : IsHalfTurn g) (w : A=A.image g.map) : 2 ∣ (verts A).card :=
  paired_card (vertex_twice g) (fun _ => h.moved_vertex w) (fun _ _ => vertex_new g _)

theorem edge_fixed (h : IsHalfTurn g) (p : Pt) (i : I) :
    twinEdge g (side p i)=side p i ↔ g.map p=p+dir i := by
  rw [h.side_target,← side_opposite p i]
  constructor
  · intro d
    exact add_right_cancel (show g.map p+(delta (i+3)).1=(p+dir i)+(delta (i+3)).1
      from congrArg Prod.fst d)
  intro t
  rw [t]

end IsHalfTurn

end Hex.Honey
