import NonaGate

/-! Recover each 33-cell side in the frame of its contact with
the shared end. This step does not assume that all contacts are binary. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
variable (D : World) {i j r h : D.Area} {t u : D.Gate} {k : ℕ}

namespace NineArm
variable {D} (x : D.NineArm t i)

noncomputable def tail := D.wing i x.tip x.post
noncomputable def body := D.branchBody i t ∪ x.tail

theorem short (hk : 3≤k) (a : Optimal D.A k) :
    x.body ⊆ D.A ∧ x.body.card=33 := by
  have u := D.optimal_compact hk a i
  obtain ⟨z,m⟩ := D.wing_size (D.trim_optimal hk a x.post) x.edge.count
    x.edge.near x.edge.parent
  have d := Disjoint.mono_left (show D.branchBody i t ⊆ D.clip i from sdiff_subset)
    (D.wing_disjoint x.edge.sep x.edge.near x.edge.parent)
  refine ⟨union_subset (sdiff_subset.trans (D.clip_card u).1) z,?_⟩
  rw [body,tail,card_union_of_disjoint d,D.body_count u x.inside,m,
    (D.clip_counts hk a i).2.1 x.small,(D.six_optimal hk a x.leaf).2.2.2,
    formula]
  decide

theorem post_ne : x.post≠t := fun e =>
  x.color (congrArg (fun v : D.Gate => D.hue v.val) e.symm)

theorem off_room : Apart x.tail (D.room t.val) := by
  intro p m q r e
  obtain ⟨v,y,z⟩ := overlap_corner e
  have s := D.wing_label x.edge.near m y
  rw [D.room_label (t:=t) r z] at s
  exact x.post_ne (D.shared_gate x.edge.sep x.edge.near x.edge.parent
    ((D.near ..).mp s) x.inside).symm

theorem off_parent (n : i≠j) (w : t ∈ D.split.neighbors j) :
    Apart x.tail (D.branchBody j t) := by
  have no : x.tip≠j := fun h => x.post_ne
    (D.shared_gate x.edge.sep x.edge.near x.edge.parent (h.symm ▸ w) x.inside).symm
  intro p m q r e
  obtain ⟨v,y,z⟩ := overlap_corner e
  have g := D.wing_label x.edge.near m y
  have b := D.body_label r z
  have h := D.leaf_site no x.edge.own g b
  rw [h] at b
  exact x.post_ne (D.shared_gate n x.inside w x.edge.parent ((D.near ..).mp b))

theorem far (n : i≠j) (w : t ∈ D.split.neighbors j) :
    Apart (D.branchBody j t) x.body :=
  (D.body_separated n.symm w x.inside).add (x.off_parent n w).symm

theorem back : Apart x.body (D.room t.val \ (D.sector i).sight t) :=
  (D.body_back.symm.add (x.off_room.symm.sub sdiff_subset)).symm

theorem outside : Disjoint x.body (D.room t.val) :=
  disjoint_union_left.mpr ⟨disjoint_left.mpr (fun _ w => D.body_off w),x.off_room.disj⟩

theorem separate (y : D.NineArm t j) (n : i≠j) : Apart x.body y.body := by
  have neq : x.post≠y.post := by
    intro e
    have g : x.post ∈ D.split.neighbors j := e.symm ▸ y.edge.parent
    exact x.post_ne (D.shared_gate n x.inside y.inside x.edge.parent g)
  have no : x.tip≠y.tip := by
    intro e
    have g : D.joint x.tip={y.post} := e.symm ▸ y.edge.own
    exact neq (singleton_inj.mp (x.edge.own.symm.trans g))
  have w : Apart x.tail y.tail := by
    intro p m q r e
    obtain ⟨v,a,b⟩ := overlap_corner e
    have g := D.wing_label x.edge.near m a
    have h := D.wing_label y.edge.near r b
    exact neq (Subtype.ext ((D.leaf_site no x.edge.own g h).symm.trans
      (D.leaf_site no.symm y.edge.own h g)))
  exact ((y.far n.symm x.inside).symm.add ((x.off_parent n y.inside).add w).symm).symm

theorem at_hub (hk : 3≤k) (a : Optimal D.A k) (G : Chart (D.hue t.val)) (o : D.Dock i t G) :
    ∃ X ∈ branchW, x.body=X.toFinset.image G.f := by
  have r := six_leaf D hk a x.edge.own x.leaf.1
  obtain ⟨p,c,F,l,z,m,n⟩ := D.hub_form hk a x.small x.inside x.edge.parent x.color
  have h := D.trim_optimal hk a x.post
  obtain ⟨L,b,y⟩ := D.wing_in_frame h x.edge n r add6_checked
  have q : Apart (hubCells.toFinset \ (Seat.cap p).toFinset) (turned p L).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← z,← n.2,← y]
    exact D.wing_far x.edge.sep x.edge.near x.edge.parent
  have valid := (spurW p l _ b q).map F
  rw [List.toFinset_append,image_union,← z,← y,← m.2] at valid
  have s := h.small i
  have f := (D.sector i).unique_touch s ((D.sector i).tag_eq.mpr ⟨o.pos,o.tag⟩) m.1
  obtain ⟨N,u,g⟩ := valid _ G f (o.two_cells s)
  refine ⟨N,u,?_⟩
  have clear : Disjoint x.tail ((D.sector i).sight t) :=
    Disjoint.mono_right (D.sight_in_clip x.inside)
      (D.wing_disjoint x.edge.sep x.edge.near x.edge.parent).symm
  rw [← g]
  change D.clip i \ (D.sector i).sight t ∪ x.tail =
    (D.clip i ∪ x.tail) \ (D.sector i).sight t
  conv_rhs => rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint clear]

end NineArm
end Hex.Honey.World
