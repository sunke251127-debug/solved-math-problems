import TreeTwelve
import RootTest
import WideArm

/-! Both branches at the eight-port middle consist of an ordinary hub with one six-port leaf. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem middle_sink (a : Optimal D.A 12) (m : D.Tree12 j .middle8) (l : i ∈ D.sinkSet j) :
    (D.joint i).card≤1 := by
  obtain ⟨u,v,x,y,h,w,d,b,c⟩ := m.layout
  have e : (D.sinkSet j).card=2 := by
    have t := (D.root_profile (n:=2) (by decide) a m.gap).2.1
    rw [← D.downstream_card,d,card_empty] at t
    unfold sinkSet
    omega
  have n : x≠y := by
    rintro rfl
    rw [w] at e
    simp at e
  have o := (D.in_sinkSet.mp l).1
  have f : D.upstream i ⊆ if i=x then {u} else {v} := by
    intro r q
    have z := m.rooted.reverse_flow.mp q
    have p := (m.rooted.on_arrow z).1
    rw [h,mem_insert,mem_singleton] at p
    rcases p with rfl|rfl|rfl
    · rw [d] at z
      contradiction
    · rw [b,mem_insert,mem_singleton] at z
      rw [if_pos (z.resolve_left o)]
      simp
    rw [c,mem_insert,mem_singleton] at z
    rw [if_neg (show i ≠ x by rw [z.resolve_left o];exact n.symm)]
    simp
  have z := (D.joint_degree i).1
  rw [m.rooted.sink_out l,card_empty,add_zero] at z
  rw [← z]
  exact (card_le_card f).trans (by split <;> simp)

theorem central_leg (a : Optimal D.A 12) (m : D.Tree12 j .middle8)
    (p : t ∈ D.joint j) : Nonempty (D.Leg j t 0 D.StandardSix) := by
  have z := m.rooted
  obtain ⟨h,r,x⟩ := D.pair_regions p
  have b : h ∈ D.hubs := by
    rcases D.adj_arrows z.binary (show D.AdjArea j h from ⟨r,t,p,x⟩) with g|g
    · obtain ⟨_,_,_,_,_,_,e,_⟩ := m.layout
      rw [e] at g
      contradiction
    exact (D.in_hubSet.mp (z.root_in g)).2
  obtain ⟨u,c,e⟩ := D.standard_pair z.sep (z.hub r b) x
  have y : u ∈ D.joint h := by rw [e];simp
  obtain ⟨i,g,l⟩ := D.pair_regions y
  have v : i ≠ j := by
    rintro rfl
    have eq : u=t := D.shared_gate r (D.at_joint.mp x).1 (D.at_joint.mp p).1
      (D.at_joint.mp y).1 (D.at_joint.mp l).1
    exact c (eq ▸ rfl)
  have f := (D.at_downstream z.binary).mpr ⟨g,u,y,l,(D.standard_slot z.sep (z.hub r b) y).1⟩
  have i₀ := (z.on_arrow f).2.resolve_left v
  have n := (D.in_sinkSet.mp i₀).2
  have s : D.joint i={u} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr l)
      (by rw [card_singleton];exact D.middle_sink a m i₀)
  exact ⟨⟨h,i,u,p,x,b,⟨g,s,y,D.binary_joint z.binary y⟩,z.six v n,n,
    (D.clip_counts (by decide) a i).2.2.2 (z.six v n).1,v,r,c,e,D.binary_joint z.binary p⟩⟩

end Hex.Honey.World
