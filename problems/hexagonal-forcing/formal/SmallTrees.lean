import Wings
import Catalogue

/-! The region tree with two regions or three regions and a hub.
This is a consequence of the incidence tree and the two required
colours at a hub, independent of any candidate coordinate list. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}

variable {r : D.Area} {u : D.Gate}

theorem single_joint (C : Fintype.card D.Area=2) (n : i ≠ j) :
    ∃ t, D.joint i={t} ∧ D.joint j={t} ∧ D.numRegion t=2 := by
  have all {x : D.Area} {g : D.Gate} (h : g ∈ D.joint x) :
      D.numRegion g=2 ∧ ∀ v, g ∈ D.split.neighbors v := by
    have q := (D.at_joint.mp h).2
    rw [← D.area_card] at q
    have a := eq_univ_of_card _ (show (D.adjacentAreas g).card=Fintype.card D.Area from
      le_antisymm (card_le_univ _) (by omega))
    rw [← D.area_card,a,card_univ]
    exact ⟨C,fun v => D.at_area.mp (by rw [a];simp)⟩
  obtain ⟨t,m⟩ := D.joint_exists (by omega) i
  obtain ⟨g,x⟩ := all m
  have f (v : D.Area) : D.joint v={t} := by
    apply Subset.antisymm
    · intro u e
      exact mem_singleton.mpr (D.shared_gate n (x _) (x _) ((all e).2 _) ((all e).2 _))
    exact singleton_subset_iff.mpr (D.at_joint.mpr ⟨x v,g.ge⟩)
  exact ⟨t,f _,f _,g⟩

theorem pair_regions (m : t ∈ D.joint i) :
    ∃ x, x ≠ i ∧ t ∈ D.joint x := by
  have q := (D.at_joint.mp m).2
  obtain ⟨x,w,h⟩ := exists_mem_ne
    (show 1 < (D.adjacentAreas t).card by rw [D.area_card];omega) i
  exact ⟨_,h,D.at_joint.mpr ⟨D.at_area.mp w,q⟩⟩

theorem joint_colours (hk : 3 ≤ k) (a : Optimal D.A k) (m : j ∈ D.hubs)
    (c : Bool) : ∃ t ∈ D.joint j, D.hue t.val=c := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have s := D.separated (by omega) l
  letI := D.area_non (by omega) l
  obtain ⟨g,x,y⟩ := D.side_totals hk l (D.clean_min a.2.2.1 a.2.2.2).2.1
  obtain ⟨v,b,w,n,f⟩ := D.tight_contacts s l (by omega) x y m c
  obtain ⟨t,h,z⟩ := D.shares_joint v b ⟨j,w,fun e => n (e ▸ m),b,f⟩
  exact ⟨_,h,(D.side_eq s (D.gate _)).mp z⟩

structure JoinAt (j i : D.Area) (t : D.Gate) : Prop where
  sep : i ≠ j
  own : D.joint i={t}
  joint : t ∈ D.joint j
  count : D.numRegion t=2

theorem JoinAt.near {D : World} {i j : D.Area} {t : D.Gate}
    (h : D.JoinAt j i t) : t ∈ D.split.neighbors i :=
  (D.at_joint.mp (by simp [h.own])).1

theorem JoinAt.parent {D : World} {i j : D.Area} {t : D.Gate}
    (h : D.JoinAt j i t) : t ∈ D.split.neighbors j :=
  (D.at_joint.mp h.joint).1

theorem join_two (hk : 3 ≤ k) (a : Optimal D.A k) (C : Fintype.card D.Area=3)
    (h : t ∈ D.joint j) (g : u ∈ D.joint j) (d : t ≠ u) :
    ∃ x y, D.JoinAt j x t ∧ D.JoinAt j y u ∧ x ≠ y ∧ ({x,y,j} : Finset D.Area)=univ := by
  obtain ⟨x,s,p⟩ := D.pair_regions h
  obtain ⟨y,o,q⟩ := D.pair_regions g
  have z : x ≠ y := by
    rintro rfl
    exact d (D.shared_gate s (D.at_joint.mp q).1 (D.at_joint.mp g).1
      (D.at_joint.mp p).1 (D.at_joint.mp h).1)
  have all : ({x,y,j} : Finset D.Area)=univ := eq_univ_of_card _ (by simp [z,s,o,C])
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have pre := (D.centre_charge (by omega) l (D.clean_min a.2.2.1 a.2.2.2).2.1).2.2
  rw [C,← all,sum_insert (by simp [z,s]),sum_insert (by simp [o]),sum_singleton] at pre
  have yj : 1 < (D.joint j).card := one_lt_card.mpr ⟨_,h,_,g,d⟩
  have xj : 0 < (D.joint x).card := card_pos.mpr ⟨_,p⟩
  have zj : 0 < (D.joint y).card := card_pos.mpr ⟨_,q⟩
  have w : D.joint x={t} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr p) (by rw [card_singleton];omega)).symm
  have w' : D.joint y={u} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr q) (by rw [card_singleton];omega)).symm
  have two {t : D.Gate} (a : t ∈ D.joint j) (v : D.Area) (n : t ∉ D.joint v) :
      D.numRegion t=2 := by
    have c := (D.at_joint.mp a).2
    have k : D.adjacentAreas t ≠ univ := by
      intro E
      exact n (D.at_joint.mpr ⟨D.at_area.mp (by rw [E];simp),c⟩)
    have o := card_lt_card (show D.adjacentAreas t ⊂ univ from ⟨subset_univ _,
      fun r => k (Subset.antisymm (subset_univ _) r)⟩)
    rw [D.area_card,card_univ,C] at o
    omega
  have ax : D.JoinAt j x t := ⟨s,w,h,two h y (by simp [w',d])⟩
  have ay : D.JoinAt j y u := ⟨o,w',g,two g x (by simp [w,d.symm])⟩
  exact ⟨x,y,ax,ay,z,all⟩

theorem fork_tree (hk : 3 ≤ k) (a : Optimal D.A k) (C : Fintype.card D.Area=3)
    (m : j ∈ D.hubs) (n : i ≠ j) (b : r ≠ j) (v : i ≠ r) :
    ∃ t u, D.JoinAt j i t ∧ D.JoinAt j r u ∧ D.hue t.val ≠ D.hue u.val := by
  obtain ⟨t,h,e⟩ := D.joint_colours hk a m true
  obtain ⟨u,g,f⟩ := D.joint_colours hk a m false
  have d : t ≠ u := by rintro rfl;rw [e] at f;contradiction
  obtain ⟨x,y,ax,ay,_,all⟩ := D.join_two hk a C h g d
  have pick (i : D.Area) (n : i ≠ j) : i=x ∨ i=y := by
    have a : i ∈ ({x,y,j} : Finset D.Area) := by rw [all];simp
    simpa [n] using a
  rcases pick i n with rfl|rfl <;> rcases pick r b with rfl|rfl
  · exact (v rfl).elim
  · exact ⟨_,_,ax,ay,by rw [e,f];decide⟩
  · exact ⟨_,_,ay,ax,by rw [e,f];decide⟩
  exact (v rfl).elim
end Hex.Honey.World
