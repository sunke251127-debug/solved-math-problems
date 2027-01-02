import FarPair

/-! Separation of a two-region branch from any competing branch, with no assumption on the two hub arities. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace FarLeg
variable {D} (x : D.FarLeg j t) {b : D.Block}
include x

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

theorem apart_leaf (y : D.JoinAt j i u) (a : D.Binary)
    (ne : t≠u) : Apart x.cells (D.wing j i u) := by
  have mh : u ∉ D.joint x.hub := by
    intro h
    exact ne (D.shared_gate x.diff (D.at_joint.mp h).1 y.parent x.inside x.parent)
  have e : i≠x.hub := by
    rintro rfl
    exact mh (by rw [y.own];simp)
  have r : i≠x.tip := by
    intro h
    have p : u=x.post := by
      have m : u ∈ D.joint x.tip := h ▸ (show u ∈ D.joint i by simp [y.own])
      rw [x.edge.own,mem_singleton] at m
      exact m
    exact mh (p.symm ▸ x.edge.joint)
  intro p m q f z
  obtain ⟨v,g,l⟩ := overlap_corner z
  have w := D.wing_label y.near f l
  rcases x.labels m g with o|o
  · exact r (((x.only_hub a o w).resolve_left e).resolve_left y.sep)
  exact (x.only_tip a o w).elim r e

end FarLeg

namespace Leg
variable {D} {d width : ℕ} {P : D.Area → Prop}
  (x : D.Leg j t d P width) (y : D.FarLeg j u)
include x y

theorem different_legs (a : D.Binary) (ne : t ≠ u) : Apart x.cells y.cells := by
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

end Leg
end Hex.Honey.World
