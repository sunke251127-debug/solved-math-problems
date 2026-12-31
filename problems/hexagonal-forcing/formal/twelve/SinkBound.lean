import StarCriterion

/-! Sharp restriction on the number of parents of a nonexceptional sink. If it receives from the root, at least one ordinary hub has been lost. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {n : ℕ}
theorem sink_bound (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1)
    (h : i ∈ D.sinkSet r) : (D.joint i).card ≤ n := by
  have s := (D.one_root p a g).1
  have z := (D.joint_degree i).1
  rw [s.sink_out h,card_empty,add_zero] at z
  have f : 2*(D.hubSet r).card+(D.zeroPorts r).card=2*n := (D.root_profile p a g).1
  by_cases b : r ∈ D.upstream i
  · have u : D.upstream i ⊆ insert r (D.hubSet r) := fun _ l =>
      mem_insert.mpr (s.on_arrow (s.reverse_flow.mp l)).1
    have l := (card_le_card u).trans (card_insert_le _ _)
    have y := card_pos.mpr (show (D.downstream r).Nonempty from ⟨_,s.reverse_flow.mp b⟩)
    rw [D.downstream_card] at y
    omega
  have u : D.upstream i ⊆ D.hubSet r := by
    intro j l
    exact (s.on_arrow (s.reverse_flow.mp l)).1.resolve_left fun e => b (e ▸ l)
  have := card_le_card u
  omega

theorem degree_off_root (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1)
    (d : i≠r) : (D.joint i).card ≤ max 2 n := by
  by_cases h : i ∈ D.hubs
  · obtain ⟨s,w,_⟩ := D.one_root p a g
    obtain ⟨x,y⟩ := s.hub_out (by omega) (D.in_hubSet.mpr ⟨d,h⟩)
    have u := (D.joint_degree i).1
    rw [x,y,card_empty] at u
    omega
  exact (D.sink_bound p a g (D.in_sinkSet.mpr ⟨d,h⟩)).trans (le_max_right ..)

theorem fork_of_degree (a : Optimal D.A 12) (q : (D.clip i).card=22)
    (b : 3≤(D.joint i).card) : D.Tree12 i .fork6 := by
  obtain ⟨r,g,_⟩ := D.unique_gap (n:=2) a
  have f : i=r := by
    by_contra h
    have := D.degree_off_root (n:=2) (by decide) a g h
    omega
  subst i
  obtain ⟨k,z⟩ := D.tree_of_twelve a g
  cases k
  · have := (D.clip_counts (by decide) a _).2.1 (z.four_ports a).1
    omega
  · have u : (D.joint r).card=2 := (congrArg Prod.snd z.code).symm
    omega
  · exact z
  · have u : (D.joint r).card=1 := (congrArg Prod.snd z.code).symm
    omega
  have u : (D.joint r).card=2 := (congrArg Prod.snd z.code).symm
  omega

end Hex.Honey.World
