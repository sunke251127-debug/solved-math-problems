import StarSound
import StarMinimum
import NonaCount

/-! The reduced family represents its whole class as soon as the finite congruence invariants separate it. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {x y z w : Panel} {L R : List Panel} {g : Pose} {s : Seat}


namespace Desk12
variable {D : Desk12} {n : ℕ} {keys : List ℤ}

theorem Approved.keeper (u : D.Approved) (h : StarStart) :
    ∀ B ∈ D.shapes, Class12 .star4 B.toFinset ∧ B.Nodup := by
  intro B m
  obtain ⟨q,j,rfl⟩ := List.mem_map.mp m
  exact u.sound h (List.mem_filter.mp j).1

theorem catalogue (h : StarStart) (a : D.Approved) (l : D.Lists) (p : D.Exhaustive)
    (s : D.Normalizes) (f : D.shapes.map shortKey=keys) (d : keys.Nodup) (e : keys.length=n) :
    D.shapes.length=n ∧ Represents (Class12 .star4)
      (fun i : Fin D.shapes.length => (D.shapes.get i).toFinset) := by
  have g := a.keeper h
  have v : Tagged D.shapes keys 12 := ⟨fun B m => ⟨(g B m).1.1,(g B m).2⟩,f⟩
  exact v.classified d e (fun _ m => (g _ m).1)
    (fun t x => t.class12 x) (fun _ => cover_star12 (s.cover p l))

end Desk12

end Hex.Honey.Grow
