import ExtraPath
import FacesJ6
import FacesJ8

/-! The best six- and eight-end leaves, with their point of attachment. -/
namespace Hex.Honey.World
open Finset Grow Charge
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

theorem joint_arm_six (hk : 3 ≤ k) (a : Optimal D.A k) (s : D.StandardSix i)
    (v : Congruent best3_0.toFinset (D.clip i)) (p : t ∈ D.joint i) :
    D.BranchList i t branchJ6 := by
  obtain ⟨_,F,c⟩ := v
  have x := D.read_displays Fixed3A.identified Menu3A.checked Fixed3A.placed hk a
    (D.target_three s).ge c.symm
  exact D.marked_branch (D.optimal_compact hk a i) c.symm facesFixed3A (x _ p)

theorem joint_arm_eight (hk : 3 ≤ k) (a : Optimal D.A k) (g : D.gap i=1)
    (q : (D.figures i).q=8) (d : (D.figures i).D=0)
    (v : D.EightCells i) (p : t ∈ D.joint i) :
    D.BranchList i t branchJ8 := by
  have b := (D.optimal_eight hk a g q d).1.ge
  rcases v with ⟨_,F,c⟩|⟨_,F,c⟩
  · have x := D.read_displays Fixed4A.identified Menu4A.checked Fixed4A.placed hk a b c.symm
    exact D.marked_branch (D.optimal_compact hk a i) c.symm facesFixed4A (x _ p)
  have x := D.read_displays Fixed4C.identified Menu4C.checked Fixed4C.placed hk a b c.symm
  exact D.marked_branch (D.optimal_compact hk a i) c.symm facesFixed4C (x _ p)

end Hex.Honey.World
