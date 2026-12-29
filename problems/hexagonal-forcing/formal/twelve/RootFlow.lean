import OrdinaryFlow

/-! Coverage, degree restrictions and the possible root profiles for all k = 4n+4. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k n : ℕ}

namespace Rooted
variable {D} (s : D.Rooted r)
include s

theorem root_out : D.downstream r ⊆ D.sinkSet r := by
  intro j h
  exact (s.on_arrow h).2.resolve_left ((D.at_downstream s.binary).mp h).1

theorem root_in : D.upstream r ⊆ D.hubSet r := by
  intro j h
  exact (s.on_arrow (s.reverse_flow.mp h)).1.resolve_left ((D.at_upstream s.binary).mp h).1

theorem from_hub (i : D.Area) :
    D.downstream i ⊆ insert r (D.sinkSet r) := by
  intro j a
  exact mem_insert.mpr (s.on_arrow a).2

theorem feeder (p : 1 < Fintype.card D.Area) (h : i ∈ D.sinkSet r) :
    i ∈ D.downstream r ∨ ∃ j ∈ D.hubSet r, i ∈ D.downstream j := by
  have e := (D.joint_degree i).1
  rw [s.sink_out h] at e
  obtain ⟨j,m⟩ := card_pos.mp (show 0 < (D.upstream i).card by
    have := card_pos.mpr (D.joint_exists p i)
    rw [card_empty] at e
    omega)
  have u := s.reverse_flow.mp m
  rcases (s.on_arrow u).1 with rfl|a
  · exact .inl u
  exact .inr ⟨j,a,u⟩

theorem arrows_to_root :
    D.upstream r=(D.hubSet r).filter (fun i => r ∈ D.downstream i) := by
  ext i
  rw [mem_filter]
  exact ⟨fun h => ⟨s.root_in h,s.reverse_flow.mp h⟩,fun h => s.reverse_flow.mpr h.2⟩

end Rooted

theorem root_degrees (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1) :
    let q := (D.figures r).q
    let d := (D.joint r).card
    let z := (D.downstream r).card
    let u := (D.upstream r).card
    (q=4 ∧ 2≤n ∧ d=4 ∧ z=4 ∧ u=0) ∨
    (q=6 ∧ 2≤d ∧ d≤min (n+1) 6 ∧ z=2 ∧ u+2=d) ∨
    (q=8 ∧ 1≤d ∧ d≤min n 8 ∧ z=0 ∧ u=d) := by
  obtain ⟨s,c,_,b,_,e⟩ := D.one_root p a g
  have f := card_le_card s.root_in
  unfold hubSet at f
  have y := card_pos.mpr (D.joint_exists (show 1<Fintype.card D.Area by omega) r)
  have w := D.downstream_card r
  have t := D.joint_degree r
  have v := D.root_profile p a g
  dsimp only
  omega

end Hex.Honey.World
