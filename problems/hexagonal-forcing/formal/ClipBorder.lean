import AnchorLift
import Spread
import CutFace

/-! Which vertices of a clipped region must also be controlled by a
different region? The answer is precisely the visible part of its
shared terminals. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}

variable {v : V} {b : D.Block} {p : Pt}

theorem cell_split (m : p ∈ D.A) : (∃ j : D.Area, p ∈ j.val) ∨ ∃ u : D.Gate, p ∈ D.room u.val := by
  rw [← D.full] at m
  rcases mem_union.mp m with r|r
  · rw [← regions_all D.rest] at r
    exact .inl ((regions D.rest).at_all.mp r)
  exact .inr (D.terminals.at_all.mp r)

theorem near_shared (n : t.val ∈ D.sites i) :
    t ∈ D.joint i ↔ ¬ D.Alone i t.val := by
  refine ⟨D.joint_shared,fun h => ?_⟩
  unfold Alone at h
  push Not at h
  obtain ⟨j,m,l⟩ := h
  apply D.at_joint.mpr
  refine ⟨(D.near ..).mp n,?_⟩
  rw [← D.area_card]
  have a := D.at_area.mpr ((D.near ..).mp n)
  have b := D.at_area.mpr ((D.near ..).mp m)
  exact one_lt_card.mpr ⟨_,b,_,a,l⟩

theorem room_sight (hk : 3 ≤ k) (a : Optimal D.A k) (h : (D.sector i).Compact)
    (n : t.val ∈ D.sites i) (o : D.Alone i t.val) :
    D.room t.val=(D.sector i).sight t := by
  have r : D.numRegion t < 2 := by
    by_contra! e
    exact D.joint_shared (D.at_joint.mpr ⟨(D.near ..).mp n,e⟩) o
  have z := D.gate_size hk a.2.2.1 a.2.2.2 t
  have w := ((D.sector i).sight_pair h ((D.near ..).mp n)).2
  symm
  apply eq_of_subset_of_card_le
  · exact filter_subset ..
  omega

theorem own_cell (hk : 3 ≤ k) (a : Optimal D.A k) (h : (D.sector i).Compact)
    (s : D.lab v ∈ D.sites i) (r : D.Alone i (D.lab v))
    (m : p ∈ D.A) (w : v ∈ corners p) : p ∈ D.clip i := by
  rcases D.cell_split m with ⟨j,d⟩|⟨t,d⟩
  · have e := r _ (D.atVertex (mem_verts.mpr ⟨p,d,w⟩))
    subst j
    exact mem_union_left _ d
  have e := D.room_label d w
  rw [e] at s r
  rw [D.room_sight hk a h s r] at d
  exact mem_union_right _ ((D.sector i).in_visible.mpr ⟨t,(D.near ..).mp s,d⟩)

/-- Interface vertices, using only the labels and the clip. -/
noncomputable def interfaceV (i : D.Area) :=
  (verts (D.clip i)).filter fun v => ¬ D.Alone i (D.lab v)

theorem clip_label (m : v ∈ verts (D.clip i)) : D.lab v ∈ D.sites i := by
  rw [clip,verts_union] at m
  rcases mem_union.mp m with n|n
  · exact D.atVertex n
  obtain ⟨p,w,d⟩ := mem_verts.mp n
  obtain ⟨t,r,g⟩ := (D.sector i).in_visible.mp w
  rw [D.room_label (t:=t) (mem_filter.mp g).1 d]
  exact (D.near ..).mpr r

theorem overlap (hk : 3 ≤ k) (a : Optimal D.A k) (h : (D.sector i).Compact)
    (m : v ∈ verts (D.clip i)) (w : v ∈ verts (D.A \ D.clip i)) : v ∈ D.interfaceV i := by
  obtain ⟨p,n,d⟩ := mem_verts.mp w
  obtain ⟨u,y⟩ := mem_sdiff.mp n
  exact mem_filter.mpr ⟨m,fun r => y (D.own_cell hk a h (D.clip_label m) r u d)⟩

theorem in_interface : v ∈ D.interfaceV i ↔
    ∃ t ∈ D.joint i, v ∈ verts ((D.sector i).sight t) := by
  constructor
  · intro m
    obtain ⟨x,d⟩ := mem_filter.mp m
    have r : D.lab v ∈ D.tops := by
      by_contra e
      exact d (D.middle_unique (D.atMiddle.mpr ⟨D.clip_label x,e⟩))
    rw [clip,verts_union] at x
    have y := (mem_union.mp x).elim (fun w => D.eye_at w r) id
    obtain ⟨p,w,d'⟩ := mem_verts.mp y
    obtain ⟨t,u,b⟩ := (D.sector i).in_visible.mp w
    rw [D.room_label (t:=t) (mem_filter.mp b).1 d'] at d
    exact ⟨t,(D.near_shared ((D.near ..).mpr u)).mpr d,mem_verts.mpr ⟨p,b,d'⟩⟩
  rintro ⟨t,m,u⟩
  obtain ⟨p,n,b⟩ := mem_verts.mp u
  refine mem_filter.mpr ⟨mem_verts.mpr ⟨p,mem_union_right _
    ((D.sector i).in_visible.mpr ⟨t,(D.at_joint.mp m).1,n⟩),b⟩,?_⟩
  rw [D.room_label (t:=t) (mem_filter.mp n).1 b]
  exact D.joint_shared m

theorem to_other (hk : 3 ≤ k) (a : Optimal D.A k) (h : (D.sector i).Compact)
    (m : v ∈ outsidePart D.A (D.clip i) (D.interfaceV i)) :
    ∃ j, j ≠ i ∧ D.lab v ∈ D.sites j := by
  haveI : Nonempty D.Area := ⟨i⟩
  by_contra! no
  have o : D.Alone i (D.lab v) := fun j r => Classical.byContradiction fun e => no j e r
  rcases mem_union.mp m with l|l
  · obtain ⟨u,g⟩ := mem_sdiff.mp l
    obtain ⟨p,r,b⟩ := mem_verts.mp u
    obtain ⟨j,t⟩ := D.inside_some (D.lab v)
    rw [o j t] at t
    exact g (mem_verts.mpr ⟨p,D.own_cell hk a h t o r b,b⟩)
  exact (mem_filter.mp l).2 o

end Hex.Honey.World
