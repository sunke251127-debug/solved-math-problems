import Roster12
import SignCarrier
import TurnCarrier
import MirrorMove
import SymTwelve
import QuarticProof

/-! The tests in a pairing matrix are genuine lattice symmetries. They are stable under moving a drawing, including a change of orientation. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}


theorem Test.half_iff : Test.half.holds A ↔ Twofold A := by
  simp [Test.holds,Test.flag,Twofold,IsHalfTurn]

theorem Test.keep_iff : Test.keep.holds A ↔ AxisSign false A := by
  simp [Test.holds,Test.flag,AxisSign,and_assoc]

theorem Test.swap_iff : Test.swap.holds A ↔ AxisSign true A := by
  simp [Test.holds,Test.flag,AxisSign,and_assoc]

theorem Test.mirror_iff : Test.mirror.holds A ↔ ParityMotion true A A := by
  rfl

theorem Test.moved_iff : Test.nontrivial.holds A ↔ Twofold A ∨ ParityMotion true A A := by
  constructor
  · rintro ⟨g,f,e⟩
    cases h : g.mirror
    · exact .inl ⟨g,⟨h,by simpa [Test.flag,h] using f⟩,e⟩
    exact .inr ⟨g,h,e⟩
  rintro (⟨g,⟨_,i⟩,e⟩|⟨g,m,e⟩)
  · exact ⟨g,by simp [Test.flag,i],e⟩
  exact ⟨g,by simp [Test.flag,m],e⟩

theorem Test.stable (f : Test) : Stable f.holds := by
  intro A B h x
  cases f
  · exact half_iff.mpr (h.take_half (half_iff.mp x))
  · exact keep_iff.mpr (h.take_axis (keep_iff.mp x))
  · exact swap_iff.mpr (h.take_axis (swap_iff.mp x))
  · exact mirror_iff.mpr (h.take_mirror (mirror_iff.mp x))
  exact moved_iff.mpr ((moved_iff.mp x).imp h.take_half h.take_mirror)

theorem Test.symmetry (a : Optimal A 12) : Test.nontrivial.holds A ↔ ¬Asymmetric A := by
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  have x : ¬Threefold A := D.no_thirds (n:=2) a
  have z : 0<A.card := card_pos.mpr D.flat.non
  rw [moved_iff,← PointGroup.asymmetric_iff z, PointGroup.bare_iff]
  change _ ↔ ¬((¬Twofold A ∧ ¬Threefold A) ∧ ¬ParityMotion true A A)
  tauto

theorem Test.old_half : Quartic.HalfTurn A ↔ Twofold A := by
  constructor
  · rintro ⟨g,h,t,w⟩
    exact ⟨g,⟨h,t⟩,w.symm⟩
  rintro ⟨g,⟨h,t⟩,w⟩
  exact ⟨g,h,t,w.symm⟩

end Saddle
end Grow
end Hex.Honey
