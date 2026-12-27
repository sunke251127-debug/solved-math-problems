import TailsP8
import RootProfile
import RootTables

/-! Each possible eight-port leaf comes with an identified position
in its own chart, including the cases with more than 128 rows. -/
namespace Hex.Honey.World
open Finset Grow Charge
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem eight_leaf (hk : 3 ≤ k) (a : Optimal D.A k) (g : D.gap i=1)
    (q : (D.figures i).q=8) (d : (D.figures i).D=0) (p : t ∈ D.joint i) :
    D.BranchList i t branchP8 := by
  obtain ⟨z,h⟩ := D.optimal_eight hk a g q d
  obtain ⟨L,w,_,F,c⟩ := coverage4 remaining4 h
  simp only [bests4,List.mem_cons,List.not_mem_nil,or_false] at w
  rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have x := D.read_displays Fixed4A.identified Menu4A.checked Fixed4A.placed hk a z.ge c.symm
    exact D.marked_branch (D.optimal_compact hk a i) c.symm armFixed4A (x _ p)
  · have x := D.read_displays Fixed4B.identified Menu4B.checked Fixed4B.placed hk a z.ge c.symm
    exact D.marked_branch (D.optimal_compact hk a i) c.symm armFixed4B (x _ p)
  · have x := D.read_displays Fixed4C.identified Menu4C.checked Fixed4C.placed hk a z.ge c.symm
    exact D.marked_branch (D.optimal_compact hk a i) c.symm armFixed4C (x _ p)
  · have x := D.read_displays Fixed4D.identified Menu4D.checked Fixed4D.placed hk a z.ge c.symm
    exact D.marked_branch (D.optimal_compact hk a i) c.symm armFixed4D (x _ p)
  · have x := D.read_displays Fixed4E.identified Menu4E.checked Fixed4E.placed hk a z.ge c.symm
    exact D.marked_branch (D.optimal_compact hk a i) c.symm armFixed4E (x _ p)
  · have x := D.read_displays Fixed4F.identified Menu4F.checked Fixed4F.placed hk a z.ge c.symm
    exact D.marked_branch (D.optimal_compact hk a i) c.symm armFixed4F (x _ p)
  · have x := D.read_displays Fixed4G.identified Menu4G.checked Fixed4G.placed hk a z.ge c.symm
    exact D.marked_branch (D.optimal_compact hk a i) c.symm armFixed4G (x _ p)
  · have x := D.read_displays Fixed4H.identified Menu4H.checked Fixed4H.placed hk a z.ge c.symm
    exact D.marked_branch (D.optimal_compact hk a i) c.symm armFixed4H (x _ p)

end Hex.Honey.World
