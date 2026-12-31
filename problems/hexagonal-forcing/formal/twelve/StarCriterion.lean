import FiveClasses

/-! At order twelve an area of degree at least four uniquely detects the four-armed tree. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k n : ℕ}

theorem star12_of_degree (a : Optimal D.A 12) (m : 4≤(D.joint i).card) :
    D.Tree12 i .star4 := by
  obtain ⟨r,g,_⟩ := D.unique_gap (n:=2) a
  obtain ⟨s,w,_⟩ := D.one_root (n:=2) (by decide) a g
  have p : 1<Fintype.card D.Area := by omega
  have z := (D.joint_degree i).1
  have l : i=r := by
    by_contra d
    by_cases h : i ∈ D.hubs
    · obtain ⟨u,v⟩ := s.hub_out p (D.in_hubSet.mpr ⟨d,h⟩)
      rw [v,card_empty,u] at z
      omega
    rw [s.sink_out (D.in_sinkSet.mpr ⟨d,h⟩),card_empty] at z
    have u : D.upstream i ⊆ insert r (D.hubSet r) := fun _ f =>
      mem_insert.mpr (s.on_arrow (s.reverse_flow.mp f)).1
    have y := (card_le_card u).trans (card_insert_le _ _)
    unfold hubSet at y
    have := (D.root_profile (n:=2) (by decide) a g).1
    omega
  subst i
  obtain ⟨c,t⟩ := D.tree_of_twelve a g
  have u := t.code
  cases c
  · exact t
  all_goals
    have z := congrArg Prod.snd u
    simp only [Kind12.code] at z
    omega

theorem star12_iff (a : Optimal D.A 12) :
    Class12 .star4 D.A ↔ ∃ i, 4≤(D.joint i).card := by
  constructor
  · intro h
    obtain ⟨i,t⟩ := Class12.read (D:=D) h
    exact ⟨i,le_of_eq (congrArg Prod.snd t.code)⟩
  rintro ⟨i,m⟩
  exact ⟨a,D,rfl,i,D.star12_of_degree a m⟩

namespace Tree12
variable {D} (z : D.Tree12 r .star4)
include z

theorem four_ports (a : Optimal D.A 12) : r ∈ D.hubs ∧ D.joint r=D.split.neighbors r := by
  have q : (D.figures r).q=4 := (congrArg Prod.fst z.code).symm
  have f : (D.joint r).card=4 := (congrArg Prod.snd z.code).symm
  have t := D.atHub.mpr ⟨q,(D.one_root (n:=2) (by decide) a z.gap).2.2.2.2.1⟩
  exact ⟨t,eq_of_subset_of_card_le (filter_subset _ _) (show (D.figures r).q≤_ by omega)⟩

end Tree12

end Hex.Honey.World
