import MovingBooks

/-! Short positive and negative tests on unmarked representatives. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open World PointGroup Census16
open scoped Classical
variable {A B : Finset Pt} {x y : Frame} {u v : Label} {D : World} {i j : D.Area}

open Grow
variable {L : List Pt} {g : Pose}

theorem no_symmetry (a : Optimal L.toFinset 10) (d : L.Nodup)
    (t : Quartic.value3 (Quartic.read L)≠0)
    (f : Quartic.hand (Quartic.value (Quartic.read L))≠0) : HasLabel L.toFinset plain := by
  rw [Quartic.exact_cubic d] at t
  rw [Quartic.exact_moment d] at f
  apply (plain_label a).mpr
  refine ⟨?_,fun v => f v.zero_of_flip⟩
  rintro ⟨g,⟨b,c⟩,e⟩
  exact t (Quartic.obstructs_half e.symm b c)

theorem half_sample (a : Optimal L.toFinset 10) (v : IsHalfTurn g)
    (w : aligned L L g=true) : HasLabel L.toFinset rotation :=
  (turn_label a).mpr ⟨g,v,fixed_list w⟩

theorem mirror_sample {b : Bool} (a : Optimal L.toFinset 10) (v : g.mirror=true)
    (p : (!tint g.turn)=b) (w : aligned L L g=true) : HasLabel L.toFinset (signed b) :=
  (mirror_label a).mpr ⟨g,v,p,fixed_list w⟩

end Hex.Honey.Books
