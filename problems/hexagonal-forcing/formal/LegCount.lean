import LegSpace

/-! Gluing one hub and one end to each side accounts for every cell. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j h r : D.Area} {t u v : D.Gate} {k d e p : ℕ}
set_option maxHeartbeats 480000

namespace Leg
variable {D} {P : D.Area → Prop} {w : ℕ} (x : D.Leg j t d P w)

theorem pieces : Disjoint (D.wing j x.hub t) x.tail := by
  apply disjoint_union_left.mpr
  exact ⟨Disjoint.mono_left sdiff_subset
    (D.wing_disjoint x.edge.sep x.edge.near x.edge.parent),
    Disjoint.mono_left sdiff_subset x.off_room.symm.disj⟩

theorem sizes (hk : 3≤k) (a : Optimal D.A k) :
    x.cells ⊆ D.A ∧ x.cells.card=13+w := by
  obtain ⟨y,m⟩ := D.wing_size (D.trim_optimal hk a t) x.pair x.inside x.parent
  obtain ⟨z,r⟩ := D.wing_size (D.trim_optimal hk a x.post) x.edge.count
    x.edge.near x.edge.parent
  refine ⟨union_subset y z,?_⟩
  rw [cells,card_union_of_disjoint x.pieces,tail,m,r,(D.clip_counts hk a x.hub).2.1 x.small,
    x.area]

theorem clear (b : D.Binary) : Disjoint (D.clip j) x.cells :=
  disjoint_union_right.mpr ⟨D.wing_disjoint x.diff x.inside x.parent,(x.tip_far b).symm.disj⟩

theorem all {Q : D.Area → Prop} (x : D.Leg j t d P) (y : D.Leg j u e Q) (hk : 3≤k) (a : Optimal D.A k)
    (w : k=11+d+p+e) (s : d+p+e≤3) (c : (D.clip j).card=22+9*p) (b : D.Binary) (ne : t≠u) :
    D.A=D.clip j ∪ x.cells ∪ y.cells := by
  obtain ⟨z,m⟩ := x.sizes hk a
  obtain ⟨r,n⟩ := y.sizes hk a
  symm
  apply eq_of_subset_of_card_le
    (union_subset (union_subset (D.clip_card (D.optimal_compact hk a j)).1 z) r)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨y.clear b,(x.separate y b ne).disj⟩),
    card_union_of_disjoint (x.clear b),m,n,c,a.2.2.2,formula]
  unfold sizeFormula
  split_ifs <;> omega

end Leg
end Hex.Honey.World
