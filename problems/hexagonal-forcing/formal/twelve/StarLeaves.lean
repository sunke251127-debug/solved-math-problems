import StarCriterion

/-! At every port there is one complete six-terminal leaf, disjoint from the other three. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k n : ℕ}

namespace Tree12
variable {D} (z : D.Tree12 r .star4)
include z

theorem star_leaf (a : Optimal D.A 12) (p : t ∈ D.split.neighbors r) :
    ∃ i, D.JoinAt r i t ∧ D.StandardSix i := by
  obtain ⟨_,_,_,_,e,_⟩ := z.layout
  have s := z.rooted
  have m : t ∈ D.joint r := by rwa [(z.four_ports a).2]
  obtain ⟨i,n,w⟩ := D.pair_regions m
  have f : i ∉ D.hubs := fun g => notMem_empty i
    (e ▸ (show i ∈ D.hubSet r from D.in_hubSet.mpr ⟨n,g⟩))
  have b : (D.joint i).card≤1 := by
    have x := (D.joint_degree i).1
    rw [s.sink_out (D.in_sinkSet.mpr ⟨n,f⟩),card_empty,add_zero] at x
    rw [← x]
    have y : D.upstream i ⊆ {r} := by
      intro j g
      exact mem_singleton.mpr ((s.on_arrow (s.reverse_flow.mp g)).1.resolve_right
        (fun h => notMem_empty j (e ▸ h)))
    exact (card_le_card y).trans (card_singleton _).le
  have u : D.numRegion t=2 := by
    rw [← D.area_card,D.neighbours_of s.binary w m n,card_pair n]
  exact ⟨i,⟨n,(eq_of_subset_of_card_le (singleton_subset_iff.mpr w)
    (by rw [card_singleton];exact b)).symm,m,u⟩,s.six n f⟩

end Tree12

end Hex.Honey.World
