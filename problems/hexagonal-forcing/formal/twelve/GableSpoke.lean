import NonaCover

/-! A two-region arm of any of the remaining lengths stays clear of the six-cell terminal away from its own port. Neither side of the arm is required to be a standard hub. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ} {Z P Q W : Stock}

structure Spoke (t : D.Gate) (i : D.Area) where
  tip : D.Area
  post : D.Gate
  inside : t ∈ D.split.neighbors i
  edge : D.JoinAt i tip post
  post_ne : post≠t

namespace Spoke
variable {D} (x : D.Spoke t i)

noncomputable def tail := D.wing i x.tip x.post
noncomputable def body := D.branchBody i t ∪ x.tail

theorem subset (a : Optimal D.A 10) : x.body ⊆ D.A := by
  have u := D.optimal_compact (by decide) a i
  have h := (D.wing_size (D.trim_optimal (by decide) a x.post) x.edge.count
    x.edge.near x.edge.parent).1
  exact union_subset (sdiff_subset.trans (D.clip_card u).1) h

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

theorem from_left (y : D.NineArm t j) (n : i≠j) : Apart x.body y.body := by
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


end Spoke

end World
end Hex.Honey
