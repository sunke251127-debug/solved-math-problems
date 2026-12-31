import TintAxis
import MirrorRemainder

/-! Extract a wheel directly from the geometric symmetry of any optimum. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

theorem preserve_exclusions (hk : 3≤k) (a : Optimal A k) (p : AxisSign false A) :
    k%8≠7 ∧ k%8≠0 := by
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  obtain ⟨g,e,c,u⟩ := p
  let w : D.Wheel := ⟨g,g.mirror_square e (card_pos.mpr D.flat.non) u,
    by rw [funext g.action];exact u⟩
  exact ⟨w.exclude_seven hk a e c,w.exclude_zero hk a e c⟩

end Hex.Honey
