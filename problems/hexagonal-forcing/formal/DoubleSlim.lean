import SlimHub6
import CapTable5

/-! The product bound alone gives 2048. The strict bias at the
shared terminal excludes this last potential competitor. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j : D.Area} {t : D.Gate}
set_option maxHeartbeats 1200000

theorem leaf_bias (w : D.joint i={t}) : 1≤D.bias {i} t := by
  rw [D.signal_diff]
  exact Nat.sub_pos_of_lt (D.signal_order (show t ∈ D.joint i by simp [w])).2

theorem five_eight_strong (a : Optimal D.A 6) (s : D.DoubleOrder 5 8) :
    2080 < (maxima D.A).card := by
  have hk : 3≤6 := by decide
  obtain ⟨c,j,i,q,b⟩ := s
  have n : i≠j := by rintro rfl;omega
  obtain ⟨t,x,y,_⟩ := D.single_joint c n
  have g := (D.small_gap hk a n.symm (.inr q)).2 b
  have v := D.branch_lower (D.optimal_compact hk a j) y (five_leaf D hk a y q) capped5
  have e := D.leaves_exact c n x
  have u := D.signal_total i t
  have j₁ := D.leaf_bias y
  rcases D.eight_signal hk a x b g with ⟨h,_⟩|⟨h,_⟩
  · have p : D.bias {i} t=96 := by rw [D.signal_diff,h];rfl
    rw [h] at u
    change 112+16=(D.rows i).card at u
    have l := Nat.mul_le_mul v u.le
    have r := Nat.mul_le_mul j₁ p.ge
    omega
  have w := (D.signal_order (show t ∈ D.joint i by simp [x])).1
  have z : 130≤(D.rows i).card := by omega
  have l := Nat.mul_le_mul v z
  have r := Nat.mul_le_mul j₁ (D.leaf_bias x)
  omega

end Hex.Honey.World
