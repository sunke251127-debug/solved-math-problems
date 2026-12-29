import LeafReserve
import RootTest

/-! If every edge at the root goes to a leaf, connectedness leaves no other areas. This distinguishes the two paths at order sixteen. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

noncomputable def firstTips (r : D.Area) := D.tipSet r ∩ D.downstream r

namespace Rooted
variable {D} (s : D.Rooted r)
include s

theorem tip_at_root (a : i ∈ D.tipSet r) :
    i ∈ D.downstream r ↔ D.AdjArea r i := by
  refine ⟨D.arrow_adj s.binary, fun m => ?_⟩
  apply (D.adj_arrows s.binary m).resolve_right
  intro h
  exact (D.in_sinkSet.mp (mem_filter.mp a).1).2 (D.in_hubSet.mp (s.root_in h)).2

theorem leaf_star (up : D.upstream r=∅) (e : D.downstream r ⊆ D.tipSet r) :
    Fintype.card D.Area ≤ (D.downstream r).card+1 := by
  let U := insert r (D.downstream r)
  have step {i j : D.Area} (a : i ∈ U) (b : D.AdjArea i j) : j ∈ U := by
    rcases mem_insert.mp a with rfl|h
    · exact mem_insert_of_mem ((D.adj_arrows s.binary b).resolve_right (by simp [up]))
    obtain ⟨m,k⟩ := mem_filter.mp (e h)
    have l := (D.joint_degree i).1
    rw [s.sink_out m,card_empty,add_zero,k] at l
    have u := (D.adj_arrows s.binary b).resolve_left (by simp [s.sink_out m])
    have v : r ∈ D.upstream i := s.reverse_flow.mpr h
    exact mem_insert.mpr (.inl (card_le_one.mp l.le j u r v))
  have all : univ ⊆ U := by
    intro j m
    apply D.all_linked (· ∈ U) _ r (mem_univ _) (mem_insert_self ..) j m
    intro i _ l _ t x y
    by_cases z : l=i
    · rw [z]
    exact ⟨fun a => step a ⟨z,t,x,y⟩,fun a => step a ⟨Ne.symm z,t,y,x⟩⟩
  rw [← card_univ]
  exact (card_le_card all).trans (card_insert_le _ _)

theorem direct_bounds :
    (D.firstTips r).card ≤ (D.downstream r).card ∧
    (D.tipSet r).card+(D.downstream r).card ≤
      (D.sinkSet r).card+(D.firstTips r).card ∧
    ((D.upstream r).card=0 → (D.downstream r).card+1 < Fintype.card D.Area →
      (D.firstTips r).card < (D.downstream r).card) := by
  have u : D.firstTips r ⊆ D.downstream r := inter_subset_right
  refine ⟨card_le_card u,?_,?_⟩
  · have v : D.tipSet r ∪ D.downstream r ⊆ D.sinkSet r :=
      union_subset (filter_subset _ _) s.root_out
    rw [firstTips,← card_union_add_card_inter]
    exact Nat.add_le_add_right (card_le_card v) _
  intro x y
  by_contra! h
  have v := eq_of_subset_of_card_le u h
  exact (s.leaf_star (card_eq_zero.mp x) (v ▸ (show D.firstTips r ⊆ D.tipSet r from inter_subset_left))).not_gt y

end Rooted

end Hex.Honey.World
