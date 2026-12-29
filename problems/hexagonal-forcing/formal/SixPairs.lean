import Bar5
import Bar7
import ShortFork
import NearAll7

/-! Coverage of the two possible ordered pairs of regions. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
variable (D : World) {k n p q : ℕ} {i j r : D.Area} {t u : D.Gate}
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000


theorem seven_branch (hk : 3≤k) (a : Optimal D.A k) (w : D.joint i={t})
    (b : (D.figures i).q=7) : D.BranchList i t branch7 :=
  D.loose_leaf hk a w b ((D.more_sizes hk a i).2.1 b).2 (by decide) loose6 nearAll7

theorem pair_58 (a : Optimal D.A 6) (s : D.DoubleOrder 5 8) : Within Bar5.family D.A := by
  have hk : 3≤6 := by decide
  obtain ⟨c,j,i,q,b⟩ := s
  have n : i≠j := by rintro rfl;omega
  obtain ⟨t,x,y,z⟩ := D.single_joint c n
  have g := (D.small_gap hk a n.symm (.inr q)).2 b
  have d := (D.more_sizes hk a i).2.2 b
  exact D.pair_whole hk a n x y z (by rw [(D.clip_counts hk a j).2.2.1 q,d.1,formula];decide)
    (five_leaf D hk a y q) (D.eight_leaf hk a g b d.2 (by simp [x])) addP8_checked
    left5_covers Bar5.right5_tail Bar5.screen

theorem pair_76 (a : Optimal D.A 6) (s : D.DoubleOrder 7 6) : Within Bar7.family D.A := by
  have hk : 3≤6 := by decide
  obtain ⟨c,j,i,q,b⟩ := s
  have n : i≠j := by rintro rfl;omega
  obtain ⟨t,x,y,z⟩ := D.single_joint c n
  exact D.pair_whole hk a n x y z (by
    rw [((D.more_sizes hk a j).2.1 q).1,(D.clip_counts hk a i).2.2.2 b,formula]
    decide) (D.seven_branch hk a y q) (six_leaf D hk a x b)
    add6_checked left7_covers Bar7.right7_tail Bar7.screen

end Hex.Honey.World
