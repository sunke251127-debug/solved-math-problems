import SixteenMotions

/-! Two obstruction tests for asymmetry. Nontrivial symmetry instead has an explicit isometry certificate. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open PointGroup
namespace Census16
variable {r : ℕ} {b s e : Bool} {u : PointGroup.Label}

open Grow
variable {L : List Pt}

theorem no_motion (a : Optimal L.toFinset 16) (d : L.Nodup)
    (t : Quartic.value3 (Quartic.read L)≠0)
    (f : Quartic.hand (Quartic.value (Quartic.read L))≠0) : HasLabel L.toFinset plain := by
  rw [Quartic.exact_cubic d] at t
  rw [Quartic.exact_moment d] at f
  apply (plain_iff a).mpr
  refine ⟨?_,fun v => f v.zero_of_flip⟩
  rintro ⟨g,⟨b,c⟩,e⟩
  exact t (Quartic.obstructs_half e.symm b c)

theorem fixed_list (w : aligned L L g=true) :
    L.toFinset=L.toFinset.image g.map := (same_iff.mp w).symm.trans (map_list ..)

theorem rotate_test (a : Optimal L.toFinset 16) (v : IsHalfTurn g)
    (w : aligned L L g=true) : HasLabel L.toFinset rotation :=
  (rotation_iff a).mpr ⟨g,v,fixed_list w⟩

theorem reflect_test (a : Optimal L.toFinset 16) (v : g.mirror=true)
    (w : aligned L L g=true) : HasLabel L.toFinset reflection :=
  (reflection_iff a).mpr ⟨g,v,fixed_list w⟩

theorem plain_else {code : World.RootData}
    (w : HasRow16 A code) (p : code≠(6,2,2,0)) (q : code≠(6,4,4,2)) :
    HasLabel A plain := plain_of_rigid w.1 (w.rigid p q)

end Census16

end Hex.Honey
