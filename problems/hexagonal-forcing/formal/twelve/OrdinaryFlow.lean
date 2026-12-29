import AreaFlow

/-! A nonroot source is an ordinary hub and has exactly two outgoing edges. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k n : ℕ}

noncomputable def hubSet (r : D.Area) := D.hubs.erase r
noncomputable def sinkSet (r : D.Area) := (univ.erase r) \ D.hubs

theorem in_hubSet : i ∈ D.hubSet r ↔ i ≠ r ∧ i ∈ D.hubs := mem_erase

theorem in_sinkSet : i ∈ D.sinkSet r ↔ i ≠ r ∧ i ∉ D.hubs := by
  simp [sinkSet]

theorem union_areas (r : D.Area) : insert r (D.hubSet r ∪ D.sinkSet r)=univ := by
  ext i
  simp only [mem_insert,mem_union,D.in_hubSet,D.in_sinkSet,mem_univ,iff_true]
  by_cases h : i=r
  · exact .inl h
  exact .inr ((em (i ∈ D.hubs)).imp (And.intro h) (And.intro h))

namespace Rooted
variable {D} (s : D.Rooted r)
include s

theorem ordinary_side (n : i ≠ r) (m : t ∈ D.joint i) :
    D.valence i t=if i ∈ D.hubs then 0 else 1 := by
  split
  · rename_i h
    exact (D.standard_slot s.sep (s.hub n h) m).1
  rename_i h
  exact ((s.six n h).2.2 _).2 _ (D.hue_port s.sep (D.at_area.mpr (D.at_joint.mp m).1))

theorem pair_flow (m : t ∈ D.joint i) (p : t ∈ D.joint j) (n : i ≠ j) :
    (D.valence i t=0 ∧ D.valence j t=1) ∨
    (D.valence i t=1 ∧ D.valence j t=0) := by
  have w := s.weight t
  rw [D.neighbours_of s.binary m p n,sum_pair n] at w
  by_cases a : i=r
  · have h := s.ordinary_side (show j≠r from fun e => n (a.trans e.symm)) p
    split at h <;> omega
  have h := s.ordinary_side a m
  split at h <;> omega

theorem reverse_flow :
    j ∈ D.upstream i ↔ i ∈ D.downstream j := by
  rw [D.at_upstream s.binary,D.at_downstream s.binary]
  constructor
  · rintro ⟨n,t,m,p,a⟩
    exact ⟨n.symm,t,p,m,((s.pair_flow m p n.symm).resolve_left (fun z => a z.1)).2⟩
  rintro ⟨n,t,m,p,a⟩
  exact ⟨n.symm,t,p,m,by have := s.pair_flow m p n.symm;omega⟩

theorem on_arrow (a : j ∈ D.downstream i) :
    (i=r ∨ i ∈ D.hubSet r) ∧ (j=r ∨ j ∈ D.sinkSet r) := by
  obtain ⟨n,t,m,p,w⟩ := (D.at_downstream s.binary).mp a
  have v := s.pair_flow m p n.symm
  refine ⟨or_iff_not_imp_left.mpr fun q => D.in_hubSet.mpr ⟨q,?_⟩,
    or_iff_not_imp_left.mpr fun q => D.in_sinkSet.mpr ⟨q,?_⟩⟩
  · by_contra c
    have := s.ordinary_side q m
    rw [if_neg c] at this
    omega
  intro c
  have := s.ordinary_side q p
  rw [if_pos c] at this
  omega

theorem sink_out (m : i ∈ D.sinkSet r) : D.downstream i=∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun j h => ?_
  obtain ⟨n,q⟩ := D.in_sinkSet.mp m
  exact q (D.in_hubSet.mp ((s.on_arrow h).1.resolve_left n)).2

theorem hub_out (p : 1 < Fintype.card D.Area) (m : i ∈ D.hubSet r) :
    (D.downstream i).card=2 ∧ (D.upstream i)=∅ := by
  obtain ⟨n,q⟩ := D.in_hubSet.mp m
  obtain ⟨t,a⟩ := D.joint_exists p i
  obtain ⟨u,f,e⟩ := D.standard_pair s.sep (s.hub n q) a
  have w : D.upstream i=∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun j h => ?_
    exact (D.in_sinkSet.mp ((s.on_arrow (s.reverse_flow.mp h)).2.resolve_left n)).2 q
  have l := (D.joint_degree i).1
  rw [w,e,card_pair (show t ≠ u from fun x => f (by rw [x])),card_empty,zero_add] at l
  exact ⟨l,w⟩

end Rooted

end Hex.Honey.World
