import Pair56
import WingMove
import LeafCoverage
import SmallTrees
import SmallPrices

/-! From the actual two-region tree to a certified representative. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}

open Grow

theorem clip_counts (hk : 3 ≤ k) (a : Optimal D.A k) (i : D.Area) :
    ((D.figures i).q=2 → (D.clip i).card=5) ∧
    (i ∈ D.hubs → (D.clip i).card=13) ∧
    ((D.figures i).q=5 → (D.clip i).card=18) ∧
    ((D.figures i).q=6 → (D.clip i).card=22) := by
  have r := D.region_list hk a.2.2.1 a.2.2.2 i
  have e := (D.clip_card (D.optimal_compact hk a i)).2
  rw [D.atHub]
  unfold Region.listed at r
  omega

theorem pair_five (a : Optimal D.A 5) (s : D.PairType) : Within (stock bank5) D.A := by
  obtain ⟨c,j,i,q,v⟩ := s
  have n : i ≠ j := by rintro rfl;omega
  obtain ⟨t,r,w,y⟩ := D.single_joint c n
  have a1 := (D.at_joint.mp (show t ∈ D.joint i by simp [r])).1
  have a2 := (D.at_joint.mp (show t ∈ D.joint j by simp [w])).1
  have h := D.trim_optimal (by decide) a t
  obtain ⟨F,f⟩ := D.dock_exists (h.small j) a2
  have b := Grow.five_leaf D (by decide) a w q F f
  have z := D.wing_placed h y n a1 f (Grow.six_leaf D (by decide) a r v) add6_checked
  refine joint_fit F Pair56pass (D.front_pair (h.small j) f) b z (D.wing_far n a1 a2) ?_
  rw [union_comm _ (D.branchBody j t),D.body_cap a2]
  obtain ⟨sub,e⟩ := D.wing_size h y a1 a2
  have k := (D.clip_counts (by decide) a j).2.2.1 q
  have g := (D.clip_counts (by decide) a i).2.2.2 v
  symm
  apply eq_of_subset_of_card_le (union_subset (D.clip_card (h.small j)).1 sub)
  rw [card_union_of_disjoint (D.wing_disjoint n a1 a2),e,k,g,a.2.2.2,formula]
  decide
end Hex.Honey.World