import MixedLeg

/-! A two-area branch whose interior tile need not be a thirteen-cell hub. Its exterior width is the sum of the two clip sizes. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

structure FarLeg (j : D.Area) (t : D.Gate) where
  hub : D.Area
  tip : D.Area
  post : D.Gate
  link : t ∈ D.joint j
  inner : t ∈ D.joint hub
  edge : D.JoinAt hub tip post
  apart : tip ≠ j
  diff : hub ≠ j
  distinct : t ≠ post
  ports : D.joint hub={t,post}
  pair : D.numRegion t=2

noncomputable def Leg.strip {D : World} {j : D.Area} {t : D.Gate} {d w : ℕ} {P : D.Area → Prop}
    (x : D.Leg j t d P w) : D.FarLeg j t :=
  ⟨x.hub,x.tip,x.post,x.link,x.inner,x.edge,x.apart,x.diff,
    fun f => x.color (congrArg (fun v : D.Gate => D.hue v.val) f),x.ports,x.pair⟩

namespace FarLeg
variable {D} (x : D.FarLeg j t) {b : D.Block}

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
  exact x.distinct f

theorem away (a : D.Binary) : Apart (D.branchBody j t) x.cells :=
  (D.wing_far x.diff x.inside x.parent).add ((x.tip_far a).symm.sub sdiff_subset)

theorem labels {p : Pt} {v : V} (g : p ∈ x.cells) (l : v ∈ corners p) :
    D.lab v ∈ D.sites x.hub ∨ D.lab v ∈ D.sites x.tip :=
  (mem_union.mp g).imp (fun m => D.wing_label x.inside m l)
    (fun m => D.wing_label x.edge.near m l)

theorem pieces : Disjoint (D.wing j x.hub t) x.tail := by
  apply disjoint_union_left.mpr
  exact ⟨Disjoint.mono_left sdiff_subset
    (D.wing_disjoint x.edge.sep x.edge.near x.edge.parent),
    Disjoint.mono_left sdiff_subset x.off_room.symm.disj⟩

theorem sizes (hk : 3≤k) (a : Optimal D.A k) :
    x.cells ⊆ D.A ∧ x.cells.card=(D.clip x.hub).card+(D.clip x.tip).card := by
  obtain ⟨y,m⟩ := D.wing_size (D.trim_optimal hk a t) x.pair x.inside x.parent
  obtain ⟨z,r⟩ := D.wing_size (D.trim_optimal hk a x.post) x.edge.count
    x.edge.near x.edge.parent
  refine ⟨union_subset y z,?_⟩
  rw [cells,card_union_of_disjoint x.pieces,tail,m,r]

theorem clear (b : D.Binary) : Disjoint (D.clip j) x.cells :=
  disjoint_union_right.mpr ⟨D.wing_disjoint x.diff x.inside x.parent,(x.tip_far b).symm.disj⟩


end FarLeg

end Hex.Honey.World
