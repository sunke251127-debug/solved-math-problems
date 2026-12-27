import SmallTrees
import EdgeWeight

/-! At zero remainder the incidence tree alternates between six-end
pieces and the four-end hubs. Each hub has one joint of each hue. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j x : D.Area} {t u : D.Gate} {k n : ℕ}

structure Alternates : Prop where
  kind : ∀ i, D.StandardHub i ∨ D.StandardSix i
  sep : D.Separated
  binary : ∀ t, (D.adjacentAreas t).card ≤ 2
  weight : ∀ t, (∑ i ∈ D.adjacentAreas t, D.valence i t)=1

theorem regular_optimum (a : Optimal D.A (4*n+3)) :
    D.Alternates ∧ D.hubs.card=n ∧ Fintype.card D.Area=2*n+1 := by
  have hk : 3 ≤ 4*n+3 := by omega
  have e := a.2.2.1
  have z := a.2.2.2
  have t : (4*n+3-3)%4=0 := by omega
  have w : (4*n+3-3)/4=n := by omega
  have l : Lower (OrderStates D.le) (4*n+3) := e ▸ D.firm (witness_iff D.A)
  have m := (D.clean_min e z).2.1
  have g := D.separated (by omega) l
  have y := D.count_areas hk l m
  rw [sum_eq_zero (fun i _ => D.no_defects hk l m (by omega) i)] at y
  have q := D.optimal_options hk e z
  rw [candidate,t,w,Options] at q
  have b := q.1
  rw [D.qty_card] at b
  have c : D.hubs=univ.filter (fun i => D.tag i=0) := by
    ext i
    have r := D.region_list hk e z i
    unfold Region.listed at r
    rw [D.atHub,mem_filter,and_iff_right (mem_univ i),tag]
    split <;> omega
  obtain ⟨_,p,r⟩ := D.side_totals hk l m
  refine ⟨⟨?_,g,?_,D.valence_total g p r⟩,c ▸ b,by omega⟩
  · intro i
    have u := (D.optimal_weights hk e z).2.1
    by_contra h
    have : 0 < D.unusual.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    omega
  intro t
  obtain ⟨_,v,_,_,p⟩ := D.six_cells hk e z t
  rw [D.area_card]
  have := p (by omega)
  omega

def Binary := ∀ t : D.Gate, (D.adjacentAreas t).card ≤ 2

theorem neighbours_of (a : D.Binary) (p : t ∈ D.joint i) (q : t ∈ D.joint j) (n : i ≠ j) :
    D.adjacentAreas t={i,j} := by
  symm
  exact eq_of_subset_of_card_le (insert_subset (D.at_area.mpr (D.at_joint.mp p).1)
    (singleton_subset_iff.mpr (D.at_area.mpr (D.at_joint.mp q).1))) (by
      simpa [n] using a t)

theorem standard_slot (a : D.Separated) (m : D.StandardHub i) (p : t ∈ D.joint i) :
    D.valence i t=0 ∧ ∀ u ∈ D.joint i, D.hue t.val=D.hue u.val → t=u := by
  obtain ⟨x,y,n,s,_,f,w,_⟩ := m.2 (D.hue t.val)
  have find (v) (b : v ∈ D.joint i) (k : D.hue t.val=D.hue v.val) : v.val=x := by
    have r := D.hue_port a (D.at_area.mpr (D.at_joint.mp b).1)
    rw [← k,s,mem_insert,mem_singleton] at r
    exact r.resolve_right (fun e => D.joint_shared b (e.symm ▸ w))
  have e := find t p rfl
  exact ⟨(congrArg (D.weight (D.hue t.val) i) e).trans f,
    fun u k w => Subtype.ext (e.trans (find u k w).symm)⟩

theorem standard_pair (a : D.Separated) (m : D.StandardHub i) (p : t ∈ D.joint i) :
    ∃ u, D.hue t.val ≠ D.hue u.val ∧ D.joint i={t,u} := by
  obtain ⟨b,_,_,s,f,_⟩ := m.2 (!D.hue t.val)
  have d := D.atPort.mp (show b ∈ D.ports (!D.hue t.val) i by rw [s];simp)
  let u : D.Gate := ⟨b,D.inTops.mpr (D.in_gate d.2)⟩
  have q : u ∈ D.joint i := (D.near_shared d.1).mpr f
  have w : D.hue u.val= !D.hue t.val := (D.side_eq a (D.gate u)).mp d.2
  refine ⟨u,by rw [w];simp,Subset.antisymm ?_ (insert_subset p (singleton_subset_iff.mpr q))⟩
  intro v n
  rw [mem_insert,mem_singleton]
  by_cases z : D.hue t.val=D.hue v.val
  · exact .inl ((D.standard_slot a m p).2 v n z).symm
  exact .inr ((D.standard_slot a m q).2 v n (w.trans ((show ∀ a b : Bool, a ≠ b → (!a)=b by decide) _ _ z))).symm

namespace Alternates
variable {D} (a : D.Alternates)
include a

theorem hub (m : i ∈ D.hubs) : D.StandardHub i :=
  (a.kind i).resolve_right (fun h => by have := (D.atHub.mp m).1;have := h.1;omega)

theorem six (m : i ∉ D.hubs) : D.StandardSix i :=
  (a.kind i).resolve_left (fun h => m h.1)

theorem neighbours (p : t ∈ D.joint i) (q : t ∈ D.joint j) (n : i ≠ j) :
    D.adjacentAreas t={i,j} :=
  D.neighbours_of a.binary p q n

theorem hub_slot (m : i ∈ D.hubs) (p : t ∈ D.joint i) :
    D.valence i t=0 ∧ ∀ u ∈ D.joint i, D.hue t.val=D.hue u.val → t=u :=
  D.standard_slot a.sep (a.hub m) p

theorem side (p : t ∈ D.joint i) :
    D.valence i t=if i ∈ D.hubs then 0 else 1 := by
  split
  · rename_i h
    exact (a.hub_slot h p).1
  rename_i h
  exact ((a.six h).2.2 _).2 _ (D.hue_port a.sep (D.at_area.mpr (D.at_joint.mp p).1))

theorem opposite (p : t ∈ D.joint i) (q : t ∈ D.joint j) (n : i ≠ j) :
    i ∈ D.hubs ↔ j ∉ D.hubs := by
  have g := a.weight t
  rw [a.neighbours p q n,sum_pair n,a.side p,a.side q] at g
  split_ifs at g <;> first | omega | tauto

theorem pair (m : i ∈ D.hubs) (p : t ∈ D.joint i) :
    ∃ u, D.hue t.val ≠ D.hue u.val ∧ D.joint i={t,u} :=
  D.standard_pair a.sep (a.hub m) p

end Alternates
end Hex.Honey.World
