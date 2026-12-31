import ForkPick

/-! The trivalent decomposition exhausts all 101 cells. The side sizes are 35, 22 and 22. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace ForkAt
variable {D} (z : D.ForkAt r)

theorem both :
    Apart (D.wing r z.west z.left) (D.wing r z.east z.right) :=
  D.wings_apart r z.westEdge.own z.eastEdge.own z.split

theorem whole (a : Optimal D.A 12) (m : D.Tree12 r .fork6) :
    D.A=D.clip r ∪ z.leg.cells ∪ D.wing r z.west z.left ∪ D.wing r z.east z.right := by
  have hk : 3≤12 := by decide
  have b := m.rooted.binary
  obtain ⟨s,p⟩ := z.leg.sizes hk a
  obtain ⟨d,e⟩ := D.wing_size (D.trim_optimal hk a z.left)
    (D.binary_joint b z.westEdge.joint) z.westEdge.near z.westEdge.parent
  obtain ⟨f,g⟩ := D.wing_size (D.trim_optimal hk a z.right)
    (D.binary_joint b z.eastEdge.joint) z.eastEdge.near z.eastEdge.parent
  have u := D.wing_disjoint z.westEdge.sep z.westEdge.near z.westEdge.parent
  have v := D.wing_disjoint z.eastEdge.sep z.eastEdge.near z.eastEdge.parent
  have q := (z.leg.apart_leaf z.westEdge b z.lt).disj
  have h := (z.leg.apart_leaf z.eastEdge b z.rt).disj
  symm
  apply eq_of_subset_of_card_le
    (union_subset (union_subset (union_subset (D.clip_card (D.optimal_compact hk a r)).1 s) d) f)
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨v,h⟩,z.both.disj⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨u,q⟩),card_union_of_disjoint (z.leg.clear b),
    (D.fork_size a m).2.1,p,e,g,(D.clip_counts hk a _).2.2.2 z.westSix.1,
    (D.clip_counts hk a _).2.2.2 z.eastSix.1,a.2.2.2,formula]
  decide

end ForkAt

end Hex.Honey.World
