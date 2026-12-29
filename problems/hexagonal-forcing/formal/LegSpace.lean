import PathLeg

/-! In a five-region path the only common quotient labels between
the two sides are already excluded by the incidence tree. This also
excludes touching along a vertex of a hexagon. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j h r : D.Area} {t u v : D.Gate} {k d e p : ℕ}
set_option maxHeartbeats 480000

theorem common_joint {b : D.Block} (n : i ≠ r) (m : b ∈ D.sites i) (a : b ∈ D.sites r) :
    ∃ t, t ∈ D.joint i ∧ t ∈ D.joint r ∧ t.val=b := by
  have z : ¬ D.Alone i b := fun v => n (v _ a).symm
  have y : ¬ D.Alone r b := fun v => n (v _ m)
  have x : b ∈ D.tops := by
    by_contra e
    exact z (D.middle_unique (D.atMiddle.mpr ⟨m,e⟩))
  exact ⟨⟨b,x⟩,(D.near_shared m).mpr z,(D.near_shared a).mpr y,rfl⟩

namespace Leg
variable {D} {P : D.Area → Prop} {w : ℕ} (x : D.Leg j t d P w) {b : D.Block}

noncomputable def tail := D.wing x.hub x.tip x.post
noncomputable def body := D.branchBody x.hub t ∪ x.tail
noncomputable def cells := D.wing j x.hub t ∪ x.tail

theorem inside : t ∈ D.split.neighbors x.hub := (D.at_joint.mp x.inner).1
include x

theorem parent : t ∈ D.split.neighbors j := (D.at_joint.mp x.link).1

theorem only_tip (a : D.Binary) (m : b ∈ D.sites x.tip) (h : b ∈ D.sites i) :
    i=x.tip ∨ i=x.hub := by
  by_cases w : i=x.tip
  · exact .inl w
  obtain ⟨u,z,r,_⟩ := D.common_joint (Ne.symm w) m h
  have eq := mem_singleton.mp (x.edge.own ▸ z : u ∈ ({x.post} : Finset D.Gate))
  subst u
  have e := D.at_area.mpr (D.at_joint.mp r).1
  rw [D.neighbours_of a z x.edge.joint x.edge.sep,mem_insert,mem_singleton] at e
  exact e

theorem only_hub (a : D.Binary) (m : b ∈ D.sites x.hub) (h : b ∈ D.sites i) :
    i=x.hub ∨ i=j ∨ i=x.tip := by
  by_cases w : i=x.hub
  · exact .inl w
  obtain ⟨v,z,r,_⟩ := D.common_joint (Ne.symm w) m h
  have e := D.at_area.mpr (D.at_joint.mp r).1
  have q : v=t ∨ v=x.post := by simpa [x.ports] using z
  rcases q with rfl|q
  · rw [D.neighbours_of a z x.link x.diff,mem_insert,mem_singleton] at e
    exact .inr (.inl (e.resolve_left w))
  subst v
  have y : x.post ∈ D.joint x.tip := by simp [x.edge.own]
  rw [D.neighbours_of a z y x.edge.sep.symm,mem_insert,mem_singleton] at e
  exact .inr (.inr (e.resolve_left w))

theorem tip_far (a : D.Binary) : Apart x.tail (D.clip j) := by
  intro p m q r e
  obtain ⟨v,y,z⟩ := overlap_corner e
  exact x.apart ((x.only_tip a (D.wing_label x.edge.near m y)
    (D.clip_label (mem_verts.mpr ⟨_,r,z⟩))).resolve_right x.diff.symm).symm

theorem off_room : Apart x.tail (D.room t.val) := by
  intro p m q r e
  obtain ⟨v,y,z⟩ := overlap_corner e
  have s := D.wing_label x.edge.near m y
  rw [D.room_label (t:=t) r z] at s
  have o := D.at_joint.mpr ⟨(D.near ..).mp s,(D.at_joint.mp x.link).2⟩
  have f := mem_singleton.mp (x.edge.own ▸ o : t ∈ ({x.post} : Finset D.Gate))
  exact x.color (congrArg (fun v : D.Gate => D.hue v.val) f)

theorem away (a : D.Binary) : Apart (D.branchBody j t) x.cells :=
  (D.wing_far x.diff x.inside x.parent).add ((x.tip_far a).symm.sub sdiff_subset)

theorem labels {p : Pt} {v : V} (g : p ∈ x.cells) (l : v ∈ corners p) :
    D.lab v ∈ D.sites x.hub ∨ D.lab v ∈ D.sites x.tip :=
  (mem_union.mp g).imp (fun m => D.wing_label x.inside m l)
    (fun m => D.wing_label x.edge.near m l)

theorem separate {Q : D.Area → Prop} {w' : ℕ} (y : D.Leg j u e Q w') (a : D.Binary) (ne : t ≠ u) :
    Apart x.cells y.cells := by
  have dist : x.hub ≠ y.hub := by
    intro z
    exact ne (D.shared_gate y.diff y.inside y.parent (z ▸ x.inside) x.parent)
  have t₀ : x.tip ≠ y.hub := fun z => x.outside (z.symm ▸ y.small)
  have t₁ : y.tip ≠ x.hub := fun z => y.outside (z.symm ▸ x.small)
  have t₂ : y.tip ≠ x.tip := by
    intro z
    have v : y.post ∈ D.joint x.tip := z ▸ (show y.post ∈ D.joint y.tip by simp [y.edge.own])
    have h := D.at_area.mpr y.edge.parent
    have e := mem_singleton.mp (x.edge.own ▸ v : y.post ∈ ({x.post} : Finset D.Gate))
    rw [e,D.neighbours_of a (show x.post ∈ D.joint x.tip by simp [x.edge.own])
      x.edge.joint x.edge.sep,mem_insert,mem_singleton] at h
    exact dist (h.resolve_left t₀.symm).symm
  intro p m q r o
  obtain ⟨v,g,l⟩ := overlap_corner o
  rcases x.labels m g with b|b <;> rcases y.labels r l with f|f
  · exact t₀.symm (((x.only_hub a b f).resolve_left dist.symm).resolve_left y.diff)
  · exact (y.only_tip a f b).elim t₁.symm dist
  · exact (x.only_tip a b f).elim t₀.symm dist.symm
  exact (x.only_tip a b f).elim t₂ t₁

end Leg
end Hex.Honey.World
