import MotionRule
import WideChannels

/-! The marked step is a disk with a matching and two verified
interfaces. It can be inserted at any position. -/
namespace Hex.Honey.Charge
open Cases

namespace Special
theorem certified : WideLaw mesh.patch tip := by
  have p := mesh.toMesh.physical fit.good.valid
  have a := all_tags.extension fit.good arcs law
    (black (p.adjacent _ _ inlet)) (black (p.adjacent _ _ outlet))
  rw [ports.1,ports.2] at a
  exact ⟨_,_,_,_,a fee,fun z i j => entries z i j⟩

theorem attached (l : ℕ) :
    ∃ P, Pending P (lengthOf l 0) ∧ Motion P l 0 := by
  obtain ⟨y,b⟩ := straight_law (r:=0) (by decide) l
  have w : Pending (straight 0 l) (22+9*0+35*l) :=
    ⟨y.disk,y.perfect,y.paired,y.last⟩
  have p := mesh.toMesh.physical fit.good.valid
  have u := mesh.first_port begins
  have h := w.add (mesh.toLayout.shell fit.positive fit.shell) p
    (o:=tip) (by decide) u (Layout.exit_ok ends) inlet outlet
  rw [show 22+9*0+35*l+44=lengthOf l 0 by unfold lengthOf;omega] at h
  exact ⟨_,h,Motion.insert b certified y.perfect p ⟨y.last,u,y.paired,inlet⟩ outlet⟩

theorem motion (l r : ℕ) : ∃ P, Pending P (lengthOf l r) ∧ Motion P l r := by
  induction r with
  | zero => exact attached l
  | succ r ih =>
    obtain ⟨P,a,b⟩ := ih
    have c := a.add more.disk more.perfect more.pos more.first more.last more.input more.output
    rw [show lengthOf l r+35=lengthOf l (r+1) by unfold lengthOf;omega] at c
    exact ⟨_,c,b.next insert_law a.pm more.perfect
      ⟨a.endAt,more.first,a.paired,more.input⟩ more.output⟩

end Special
end Hex.Honey.Charge
