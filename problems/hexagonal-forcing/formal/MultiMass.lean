import BalancedMass
import PatchProduct
import PortCubes
import ShortFork

/-! A strict secondary gap without enumerating the 4,181 assembled
figures. The rough product estimate already isolates the solo case. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}
variable {S : Finset D.Area} {f g : D.Block → Bool}
set_option maxHeartbeats 1000000


theorem six_double_mass (a : Optimal D.A 6) :
    (D.DoubleOrder 5 8 → 704 ≤ (maxima D.A).card) ∧
    (D.DoubleOrder 7 6 → 736 ≤ (maxima D.A).card) := by
  have hk : 3≤6 := by decide
  have l : Lower (OrderStates D.le) 6 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have s := D.separated (by omega) l
  constructor
  · rintro ⟨c,j,i,q,b⟩
    have n : i≠j := by rintro rfl;omega
    obtain ⟨t,w,_,_⟩ := D.single_joint c n
    have g := (D.small_gap hk a n.symm (.inr q)).2 b
    have u := D.eight_leaf_mass hk a w b g
    have v := (D.low_rows s j).2.2.1 q
    have := (Nat.mul_le_mul v u).trans (D.leaves_product c n)
    omega
  rintro ⟨c,j,i,q,b⟩
  have n : i≠j := by rintro rfl;omega
  obtain ⟨t,w,_,_⟩ := D.single_joint c n
  have u := D.six_leaf_mass hk a w b
  have v := (D.low_rows s j).2.2.2.2 q
  have := (Nat.mul_le_mul v u).trans (D.leaves_product c n)
  omega

theorem six_hub_mass (a : Optimal D.A 6) :
    (D.HubOrder 2 8 → 1152 ≤ (maxima D.A).card) ∧
    (D.HubOrder 4 6 → 1344 ≤ (maxima D.A).card) := by
  have hk : 3≤6 := by decide
  have l : Lower (OrderStates D.le) 6 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have s := D.separated (by omega) l
  constructor
  · rintro ⟨c,j,i,r,h,q,b⟩
    have n : i≠r := by rintro rfl;omega
    obtain ⟨t,u,x,y,_⟩ := D.fork_tree hk a c h (D.distinct_hub h q (by decide))
      (D.distinct_hub h b (by decide)) n
    have p := D.pos_tag q (by decide)
    have d := D.pos_tag b (by decide)
    have v := (D.low_rows s i).1 p
    have w := D.eight_leaf_mass hk a y.own d ((D.small_gap hk a n (.inl p)).2 d)
    have m := (D.hub_rows hk a h).1.ge
    have := (Nat.mul_le_mul (Nat.mul_le_mul m w) v).trans (D.three_product c x y n)
    omega
  rintro ⟨c,j,i,r,h,q,b⟩
  have n : i≠r := by rintro rfl;omega
  obtain ⟨t,u,x,y,_⟩ := D.fork_tree hk a c h (D.distinct_hub h q (by decide))
    (D.distinct_hub h b (by decide)) n
  have v := (D.low_rows s i).2.1 (D.pos_tag q (by decide))
  have w := D.six_leaf_mass hk a y.own (D.pos_tag b (by decide))
  have m := (D.hub_rows hk a h).1.ge
  have := (Nat.mul_le_mul (Nat.mul_le_mul m w) v).trans (D.three_product c x y n)
  omega

theorem short_mass (a : Optimal D.A 6) (b : D.ShortOrder) :
    720 ≤ (maxima D.A).card := by
  have hk : 3≤6 := by decide
  have l : Lower (OrderStates D.le) 6 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have s := D.separated (by omega) l
  obtain ⟨j,i,r,t,u,_,_,ne,x,y,d,q⟩ := D.short_fork a b
  have n : i≠r := by rintro rfl;exact ne (singleton_inj.mp (x.own.symm.trans y.own))
  have w := D.six_leaf_mass hk a y.own d
  have f := D.three_product b.1 x y n
  rcases q with ⟨a₁,a₂⟩|⟨a₁,a₂⟩
  · have m := (D.low_rows s j).1 a₁
    have v := (D.low_rows s i).2.2.2.1 a₂
    have := (Nat.mul_le_mul (Nat.mul_le_mul m w) v).trans f
    omega
  have m := (D.low_rows s j).2.2.2.1 a₁
  have v := (D.low_rows s i).1 a₂
  have := (Nat.mul_le_mul (Nat.mul_le_mul m w) v).trans f
  omega

theorem multi_mass (a : Optimal D.A 6) (n : Fintype.card D.Area ≠ 1) :
    704 ≤ (maxima D.A).card := by
  rcases D.six_profiles a with p|p|p|p|p|p
  · exact (n p).elim
  · exact (D.six_double_mass a).1 p
  · exact le_trans (by decide) ((D.six_double_mass a).2 p)
  · exact le_trans (by decide) ((D.six_hub_mass a).1 p)
  · exact le_trans (by decide) ((D.six_hub_mass a).2 p)
  exact le_trans (by decide) (D.short_mass a p)

end Hex.Honey.World
