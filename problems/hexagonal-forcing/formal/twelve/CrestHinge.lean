import CrestMenu
import ReedVenue

/-! Identify a two-clip branch and its zero-weight contacts from the order-ten tree. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Reed
open World Grow Grow.Saddle.Gauge
variable {D : World} {i j r l : D.Area} {t u : D.Gate} {Z S T : Stock}

theorem hinge (a : Optimal D.A 10) (m : state D i=(10,2,2,6,0))
    (p : t ∈ D.joint j) (g : t ∈ D.joint i) (pair : D.numRegion t=2)
    (x : D.JoinAt i r u) (ne : t≠u) (l₀ : (D.figures r).q=6)
    (h : i≠j) (o : r≠j) : ∃ y : D.FarLeg j t, y.NeutralSix := by
  obtain ⟨_,n,d,q,v⟩ := (state_iff a).mp m
  have e : D.joint i={t,u} := by
    symm
    exact eq_of_subset_of_card_le
      (insert_subset g (singleton_subset_iff.mpr x.joint)) (by simp [n,ne])
  have b := D.joint_cost_two (by decide) a e ne
  have l : Lower (OrderStates D.le) 10 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have t₁ := D.debit_range (by decide) l z (D.at_area.mpr (D.at_joint.mp g).1)
  have t₂ := D.debit_range (by decide) l z (D.at_area.mpr x.parent)
  rw [debit,pair] at t₁
  rw [debit,x.count] at t₂
  refine ⟨⟨i,r,u,p,g,x,o,h,ne,e,pair⟩,?_,q,v,mem_filter.mpr ⟨g,?_⟩,mem_filter.mpr ⟨x.joint,?_⟩,l₀⟩
  · change D.target i=2
    unfold demand gap at d
    omega
  · change D.valence i t=0
    omega
  change D.valence i u=0
  omega

theorem long_width (a : Optimal D.A 10) (x : D.FarLeg j t) (z : x.NeutralSix) :
    x.cells ⊆ D.A ∧ x.cells.card=44 := by
  obtain ⟨p,r⟩ := x.sizes (by decide) a
  rw [(D.clip_counts (by decide) a _).2.2.2 z.2.1,
    (D.clip_counts (by decide) a _).2.2.2 z.2.2.2.2.2] at r
  exact ⟨p,r⟩

def RightSix (T : Stock) : Prop :=
  ∀ ⦃D : World⦄ ⦃j : D.Area⦄ ⦃t : D.Gate⦄, Optimal D.A 10 → D.Binary →
    ∀ x : D.FarLeg j t, x.NeutralSix → D.FaceSide j t T x.cells

theorem right_six {B : Stock} (tail : TailList B T)
    (m0 : PortPairs best3_0 PicksA.pairs B) (m1 : PortPairs best3_1 PicksB.pairs B)
    (m2 : PortPairs best3_2 PicksC.pairs B) (m3 : PortPairs best3_3 PicksD.pairs B)
    (m4 : PortPairs other3_0 PicksE.pairs B) : RightSix T := by
  intro D j t a b x p
  refine ⟨x.away b,fun _ _ _ e => ?_⟩
  exact x.in_frame b (D.trim_optimal (by decide) a t) e
    (x.neutral_body a p m0 m1 m2 m3 m4) tail

end Books.Reed
end Hex.Honey
