import DirectDouble
import MirrorOrigin

/-! The trivial angular type is equivalent to the absolute asymmetry predicate used for the negative-incidence theorem and the order-nine counts. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

theorem asymmetric_iff (l : 0<A.card) : Has A 1 false ↔ Asymmetric A := by
  rw [bare_iff]
  constructor
  · intro p g w x
    have z := bare_iff.mpr p
    cases m : g.mirror
    · let f : Pose := ⟨0,0,false⟩
      have k : A=A.image f.map := by
        change A=A.image (fun p => (0:Pt)+p)
        simp
      rw [one_pose l z.1 w k m rfl]
      exact zero_add _
    exact (p.2 ⟨g,m,w⟩).elim
  intro v
  have q (g : Pose) (w : A=A.image g.map) (m : g.mirror=false) : g.turn=0 := by
    have e : g.center=0 := by rw [← g.home_point,g.action,v g w]
    have t := v g w (1,0)
    rw [Pose.map,m,e,zero_add] at t
    exact (by decide +kernel : ∀ i : I, Chart.rot i (1,0)=(1,0) → i=0) _ t
  refine ⟨⟨?_,?_⟩,v.no_flip⟩
  · rintro ⟨g,⟨m,t⟩,w⟩
    exact (by decide : (3:I)≠0) (t.symm.trans (q g w m))
  rintro ⟨g,⟨m,t⟩,w⟩
  rw [q g w m] at t
  exact (by decide : ¬((0:I)=2 ∨ (0:I)=4)) t

end PointGroup

end Hex.Honey
