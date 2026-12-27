import CapTable4
import MultiMass
import SpecBest3A
import SpecBest3B
import SpecBest3C
import SpecBest3D
import SpecOther3A

/-! The other three-region configurations have strictly more
maximum independent sets than the small hub bound. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}
set_option maxHeartbeats 1500000

theorem six_rows_lower (hk : 3≤k) (a : Optimal D.A k)
    (q : (D.figures i).q=6) : 44 ≤ (D.rows i).card := by
  have h := D.optimal_compact hk a i
  have z := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at z
  obtain ⟨L,m,e⟩ := match_six h q (by omega)
  rw [D.clip_mass h,e.max_count]
  simp only [Grow.matchList,bests3,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,or_assoc] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · rw [best3_0_checked.count];decide
  · rw [best3_1_checked.count];decide
  · rw [best3_2_checked.count];decide
  · rw [best3_3_checked.count];decide
  rw [other3_0_checked.count];decide

theorem short_strong (a : Optimal D.A 6) (b : D.ShortOrder) :
    2112 ≤ (maxima D.A).card := by
  have hk : 3≤6 := by decide
  have l : Lower (OrderStates D.le) 6 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have s := D.separated (by omega) l
  obtain ⟨j,i,r,t,u,_,_,ne,x,y,d,q⟩ := D.short_fork a b
  have n : i≠r := by rintro rfl;exact ne (singleton_inj.mp (x.own.symm.trans y.own))
  have w := D.six_leaf_mass hk a y.own d
  have f := D.three_product b.1 x y n
  rcases q with ⟨a₁,a₂⟩|⟨a₁,a₂⟩
  · have m := (D.low_rows s j).1 a₁
    have v := D.six_leaf_mass hk a x.own a₂
    have := (Nat.mul_le_mul (Nat.mul_le_mul m w) v).trans f
    omega
  have m := D.six_rows_lower hk a a₁
  have v := (D.low_rows s i).1 a₂
  have := (Nat.mul_le_mul (Nat.mul_le_mul m w) v).trans f
  omega

theorem wide_hub_strong (a : Optimal D.A 6) (b : D.HubOrder 4 6) :
    3072 ≤ (maxima D.A).card := by
  have hk : 3≤6 := by decide
  obtain ⟨c,j,i,r,h,q,d⟩ := b
  have n : i≠r := by rintro rfl;omega
  obtain ⟨t,u,x,y,_⟩ := D.fork_tree hk a c h (D.distinct_hub h q (by decide))
    (D.distinct_hub h d (by decide)) n
  have v := D.branch_lower (D.optimal_compact hk a i) x.own (D.four_branch hk a x.own q) capped4
  have w := D.six_leaf_mass hk a y.own (D.pos_tag d (by decide))
  have m := (D.hub_rows hk a h).1.ge
  have := (Nat.mul_le_mul (Nat.mul_le_mul m w) v).trans (D.three_product c x y n)
  omega

end Hex.Honey.World
