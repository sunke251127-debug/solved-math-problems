import CentralCover

/-! A single leaf and a two-area side at different sockets of the centre cannot overlap, even at a corner. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem Leg.apart_leaf {D : World} {d b : ℕ} {P : D.Area → Prop} {i j : D.Area}
    {t u : D.Gate} (x : D.Leg j t d P b) (y : D.JoinAt j i u) (a : D.Binary)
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

theorem make_long12 (a : Optimal D.A 12) (s : D.Rooted r)
    (m : h ∈ D.hubSet r) (d : h≠j) (p : t ∈ D.joint j) (x : t ∈ D.joint h)
    (w : ∀ i ∈ D.downstream h, i≠j → i ∈ D.sinkSet r ∧ (D.joint i).card≤1) :
    Nonempty (D.Leg j t 0 D.StandardSix) := by
  obtain ⟨o,b⟩ := D.in_hubSet.mp m
  obtain ⟨u,c,e⟩ := D.standard_pair s.sep (s.hub o b) x
  have y : u ∈ D.joint h := by rw [e];simp
  obtain ⟨i,g,l⟩ := D.pair_regions y
  have v : i ≠ j := by
    rintro rfl
    have eq : u=t := D.shared_gate d (D.at_joint.mp x).1 (D.at_joint.mp p).1
      (D.at_joint.mp y).1 (D.at_joint.mp l).1
    exact c (eq ▸ rfl)
  have f := (D.at_downstream s.binary).mpr ⟨g,u,y,l,(D.standard_slot s.sep (s.hub o b) y).1⟩
  obtain ⟨i₀,k⟩ := w i f v
  obtain ⟨b₀,n⟩ := D.in_sinkSet.mp i₀
  have z : D.joint i={u} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr l)
      (by rw [card_singleton];exact k)).symm
  exact ⟨⟨h,i,u,p,x,b,⟨g,z,y,D.binary_joint s.binary y⟩,s.six b₀ n,n,
    (D.clip_counts (by decide) a i).2.2.2 (s.six b₀ n).1,v,d,c,e,D.binary_joint s.binary p⟩⟩

end Hex.Honey.World
