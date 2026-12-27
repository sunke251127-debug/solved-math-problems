import DoubleSlim
import WideFork6
import CapTable7
import SixPairs

/-! A sharp threshold for the multi-region systems at order six.
Equality has a geometric recognition rule on just the eight-port clip. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u : D.Gate}
set_option maxHeartbeats 1500000

theorem seven_six_strong (a : Optimal D.A 6) (s : D.DoubleOrder 7 6) :
    2688 ≤ (maxima D.A).card := by
  have hk : 3≤6 := by decide
  obtain ⟨c,j,i,q,b⟩ := s
  have n : i≠j := by rintro rfl;omega
  obtain ⟨t,x,y,_⟩ := D.single_joint c n
  have u := D.six_leaf_mass hk a x b
  have v := D.branch_lower (D.optimal_compact hk a j) y (D.seven_branch hk a y q) capped7
  have := (Nat.mul_le_mul v u).trans (D.leaves_product c n)
  omega

def SlimHub : Prop :=
  Fintype.card D.Area=3 ∧ ∃ j i r : D.Area, j ∈ D.hubs ∧ D.tag i=2 ∧ D.tag r=8 ∧ D.EightCells r

theorem multi_floor (a : Optimal D.A 6) (n : Fintype.card D.Area≠1) :
    2080 ≤ (maxima D.A).card ∧ ((maxima D.A).card=2080 ↔ D.SlimHub) := by
  have back : D.SlimHub → (maxima D.A).card=2080 := by
    rintro ⟨c,j,i,r,h,b,q,d⟩
    exact (D.slim_hub_formula a c h b q).2.mpr d
  have big (w : 2080 < (maxima D.A).card) :
      2080 ≤ (maxima D.A).card ∧ ((maxima D.A).card=2080 ↔ D.SlimHub) :=
    ⟨w.le,fun h => (w.ne' h).elim,back⟩
  rcases D.six_profiles a with p|p|p|p|p|p
  · exact (n p).elim
  · exact big (D.five_eight_strong a p)
  · exact big (lt_of_lt_of_le (by decide) (D.seven_six_strong a p))
  · obtain ⟨c,j,i,r,h,b,q⟩ := p
    have v := D.slim_hub_formula a c h b q
    exact ⟨v.1,fun x => ⟨c,j,i,r,h,b,q,v.2.mp x⟩,back⟩
  · exact big (lt_of_lt_of_le (by decide) (D.wide_hub_strong a p))
  exact big (lt_of_lt_of_le (by decide) (D.short_strong a p))

end Hex.Honey.World
