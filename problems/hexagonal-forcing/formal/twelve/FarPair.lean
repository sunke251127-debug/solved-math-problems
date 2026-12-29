import FarLeg

/-! The two branches separate even when one internal tile has six rather than four sockets. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Leg
variable {D} (x : D.Leg j t 0 D.StandardSix) (y : D.FarLeg j u)
include x y

theorem opposite (a : D.Binary) (ne : t ≠ u) : Apart x.cells y.cells := by
  have dist : x.hub ≠ y.hub := by
    intro z
    exact ne (D.shared_gate y.diff y.inside y.parent (z ▸ x.inside) x.parent)
  have t₀ : x.tip ≠ y.hub := by
    intro z
    have w : u ∈ D.joint x.tip := z.symm ▸ y.inner
    have r : y.post ∈ D.joint x.tip := z.symm ▸ y.edge.joint
    rw [x.edge.own,mem_singleton] at w r
    exact y.distinct (w.trans r.symm)
  have t₁ : y.tip ≠ x.hub := by
    intro z
    have w : t ∈ D.joint y.tip := z.symm ▸ x.inner
    have r : x.post ∈ D.joint y.tip := z.symm ▸ x.edge.joint
    rw [y.edge.own,mem_singleton] at w r
    exact x.color (congrArg (fun n : D.Gate => D.hue n.val) (w.trans r.symm))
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


theorem cover12 (a : Optimal D.A 12) (o : D.StandardSix j)
    (w : (D.clip y.hub).card+(D.clip y.tip).card=44) (b : D.Binary) (ne : t≠u) :
    D.A=D.clip j ∪ x.cells ∪ y.cells := by
  obtain ⟨z,m⟩ := x.sizes (by decide) a
  obtain ⟨r,n⟩ := y.sizes (by decide) a
  have e := (D.six_optimal (by decide) a o).2.2.2
  symm
  apply eq_of_subset_of_card_le
    (union_subset (union_subset (D.clip_card (D.optimal_compact (by decide) a j)).1 z) r)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨y.clear b,(x.opposite y b ne).disj⟩),
    card_union_of_disjoint (x.clear b),m,n,w,e,a.2.2.2,formula,formula]
  decide

end Leg

end Hex.Honey.World
