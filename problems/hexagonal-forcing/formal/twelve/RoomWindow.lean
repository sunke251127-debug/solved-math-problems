import RoomCert

/-! Small witness verification. A certified room remains one when only cells outside its closed neighbourhood are added. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

def insideWindow (A H X : Finset Pt) := H ⊆ A ∧ ∀ x ∈ A, NearRoom X x → x ∈ H

instance inWinDec (A H X : Finset Pt) : Decidable (insideWindow A H X) := by
  unfold insideWindow NearRoom
  infer_instance

theorem to_board {X J : Finset Pt} (w : insideWindow A J X) (c : Cert J X) :
    Cert A X := by
  obtain ⟨s,u,z,⟨b,t⟩,d⟩ := c
  have f {i : Bool} (g : Shut J (verts X) i) : Shut A (verts X) i := by
    intro e m y
    obtain ⟨x,l,q⟩ := mem_edges.mp m
    exact g _ (mem_edges.mpr ⟨x,w.2 _ l (reach_shared q y),q⟩) y
  refine ⟨s.trans w.1,u,?_,⟨b,t.imp f f⟩,d⟩
  intro x l q
  exact z x (w.2 _ l (neighbour_of_shared_vertex (has_corner x 0) (q (has_corner x 0)))) q

theorem of_window {X J : Finset Pt} (a : Optimal A k) (h : 3≤k)
    (w : insideWindow A J X) (c : Cert J X) (p : inertia X=m) : Bears A m :=
  of_cert a h (to_board w c) p

end Grow.Rooms

end Hex.Honey
