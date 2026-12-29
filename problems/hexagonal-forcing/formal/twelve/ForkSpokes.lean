import MixedLeg

/-! Every sink in the fork is fed from a unique parent. The other member of the hub pair gives the unique long branch. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Tree12
variable {D} (m : D.Tree12 r .fork6)
include m

theorem fork_sink (a : Optimal D.A 12) (l : i ∈ D.sinkSet r) :
    (D.joint i).card≤1 := by
  obtain ⟨u,v,x,y,h,w,b,d⟩ := m.layout
  have e : (D.sinkSet r).card=3 := by
    have z := D.root_profile (n:=2) (by decide) a m.gap
    change 2*(D.hubSet r).card+(D.zeroPorts r).card=4 ∧
      2*(D.sinkSet r).card=4+(D.zeroPorts r).card ∧ _ at z
    rw [h,card_singleton] at z
    omega
  have n : y≠v ∧ y≠x := by
    have z : ({v,x} : Finset D.Area).card≤2 :=
      (card_insert_le _ _).trans (by simp)
    have k : y ∉ ({v,x} : Finset D.Area) := by
      intro d
      have t : D.sinkSet r ⊆ {v,x} := by rw [w];simp only [insert_subset_iff,singleton_subset_iff];simp [d]
      have := card_le_card t
      omega
    simpa using k
  have o := (D.in_sinkSet.mp l).1
  have f : D.upstream i ⊆ if i=y then {u} else {r} := by
    intro j q
    have z := m.rooted.reverse_flow.mp q
    have p := (m.rooted.on_arrow z).1
    rw [h,mem_singleton] at p
    rcases p with rfl|rfl
    · rw [b,mem_insert,mem_singleton] at z
      rw [if_neg (show i ≠ y by rintro rfl; exact z.elim n.1 n.2)]
      simp
    rw [d,mem_insert,mem_singleton] at z
    rw [if_pos (z.resolve_left o)]
    simp
  have z := (D.joint_degree i).1
  rw [m.rooted.sink_out l,card_empty,add_zero] at z
  rw [← z]
  exact (card_le_card f).trans (by split <;> simp)

theorem fork_edge (a : Optimal D.A 12) (z : t ∈ D.zeroPorts r) :
    ∃ i, D.JoinAt r i t ∧ D.StandardSix i := by
  obtain ⟨p,x⟩ := mem_filter.mp z
  obtain ⟨i,h,b⟩ := D.pair_regions p
  have y := m.rooted.root_out ((D.at_downstream m.rooted.binary).mpr ⟨h,t,p,b,x⟩)
  have s : D.joint i={t} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr b)
      (by rw [card_singleton];exact m.fork_sink a y)).symm
  exact ⟨i,⟨h,s,p,D.binary_joint m.rooted.binary p⟩,m.rooted.six h (D.in_sinkSet.mp y).2⟩

theorem fork_leg (a : Optimal D.A 12) (p : v ∈ D.joint r) (y : v ∉ D.zeroPorts r) :
    Nonempty (D.Leg r v 0 D.StandardSix) := by
  obtain ⟨h,d,e⟩ := D.pair_regions p
  have z := (D.at_upstream m.rooted.binary).mpr ⟨d,v,p,e,
    (show D.valence r v≠0 from fun g => y (mem_filter.mpr ⟨p,g⟩))⟩
  apply D.make_long12 a m.rooted (m.rooted.root_in z) d p e
  intro i g n
  have w := (m.rooted.on_arrow g).2.resolve_left n
  exact ⟨w,m.fork_sink a w⟩

end Tree12

end Hex.Honey.World
