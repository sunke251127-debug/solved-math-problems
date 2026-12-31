import RangeMoves
import RangeClasses

/-! Two arms on a narrow centre, exchanged either by the vertical reflection or by a half-turn. -/
namespace Hex.Honey.FourArms
open Finset ThreeArms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k n : ℕ}
variable {v p q : Pt}
open RangeProof
variable {z a b c d e f l : ℤ}

theorem right_separate (x : ∀ p ∈ X, 5≤p.1) (y : ∀ p ∈ Y, p.1≤ -1) :
    Apart X Y := by
  intro p m q n j
  have := x _ m
  have := y _ n
  have := gap (j.imp Eq.symm Adj.symm)
  omega

theorem left_out (w : Bounds X a b c d e f) (h : 5≤a) :
    ∀ p ∈ left X, p.1≤ -1 := by
  intro p l
  have := w.mirror.limits p l
  omega

theorem half_out (w : Bounds X a b c d e f) (h : 5≤a) (z : ℤ) :
    ∀ p ∈ half z X, p.1≤ -1 := by
  intro p l
  have := (w.flip z).limits p l
  omega

def across (z : ℤ) (A X : Finset Pt) := A ∪ (X ∪ half z X)
def along (A X : Finset Pt) := A ∪ both X

theorem symmetric.across_turn (u : symmetric z A) (X : Finset Pt) : Twofold (across z A X) := by
  refine ⟨halfPose z,⟨rfl,rfl⟩,?_⟩
  change _ = half z _
  rw [across,half_union,half_union,u.2,half_half,union_comm (half z X)]

theorem symmetric.along_mirror (u : symmetric z A) (X : Finset Pt) :
    ParityMotion true (along A X) (along A X) := by
  refine ⟨leftPose,rfl,?_⟩
  change _ = left _
  rw [along,left_union,u.1,left_both]

theorem mirror_range (m : Bounds A 0 4 l (z-l) (l+2) (z-l+2))
    (w : Bounds X a b c d e f) (al : 5≤a) (ab : a≤b) (lp : l≤0)
    (ep : 2≤e) (dp : d≤f-2) (fp : z-l≤f-2) :
    Bounds (along A X) (4-b) b (min l c) (f-2) (min l c+2) f := by
  have u := m.join (w.join w.mirror)
  unfold along both
  convert u using 1 <;> omega

theorem half_range (m : Bounds A 0 4 l (z-l) (l+2) (z-l+2))
    (w : Bounds X a b c d e f) (al : 5≤a) (ab : a≤b)
    (lp : l≤0) (ep : 2≤e) (fp : z-l≤f-2) :
    Bounds (across z A X) (4-b) b (z-max (z-l) (max d (z-c))) (max (z-l) (max d (z-c)))
      (4+z-f) f := by
  have u := m.join (w.join (w.flip z))
  unfold across
  convert u using 1 <;> omega

end Hex.Honey.FourArms
