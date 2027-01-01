import TwigLoads

/-! A single tile needs only local separation. Future extensions are unconstrained outside the finitely many pieces that actually occur. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}

theorem one_step (g : Pose) : ray g 1=head g := by
  simp [ray,column,ThreeArms.rise]

structure Step (A : Finset Pt) (g : Pose) : Prop where
  good : Good A
  site : (outlet g).area ⊆ A
  bare : Bare A g
  clear : Apart (A \ (outlet g).area) (ray g 1)
  live : Good (A ∪ ray g 1)

theorem Step.mouth (c : Step A g) :
    Harbors.Mouth A (outlet g).area (tip g) (rear g) := by
  refine ⟨c.good,win.mpr ?_,tip_in g,c.bare,?_⟩
  · refine ⟨([(0,0),(0,1)],[(1,0)]),by decide +kernel,c.site,_,g.chart,?_,?_⟩
    · rw [funext g.action]
      change socket.image g.map=_
      exact congrArg (fun Z : Finset Pt => Z.image g.map) (by decide +kernel)
    · rw [funext g.action,c.bare]
      simp [rear]
  · change (socket.image g.map).card=_
    rw [card_image_of_injective _ g.injective]
    decide +kernel

theorem Step.union (c : Step A g) :
    A ∪ outer g 1=A ∪ ray g 1 := by
  rw [outer,union_insert,insert_eq_of_mem (mem_union_left _ (c.site (tip_in g)))]

theorem Step.dock (c : Step A g) : Dock A (outer g 1) (tip g) := by
  have clear := enough_room c.clear
  have e : ∀ x ∈ A, x ∈ outer g 1 → x=tip g := by
    intro x a b
    rcases mem_insert.mp b with r|r
    · exact r
    by_contra h
    exact clear _ (mem_erase.mpr ⟨h,a⟩) _ r (.inl rfl)
  have s : ∀ p ∈ A, ∀ q ∈ outer g 1, Adj p q → p=tip g ∨ q=tip g := by
    intro p i q j d
    rcases mem_insert.mp j with r|r
    · exact .inr r
    left
    by_contra h
    exact clear _ (mem_erase.mpr ⟨h,i⟩) _ r (.inr d)
  have b : Good (A ∪ outer g 1) := by rw [c.union];exact c.live
  exact ⟨c.site (tip_in g),mem_insert_self ..,e,s,c.good.meets,
    induced b.meets (mem_insert_self ..) s e⟩

theorem Step.old_spots (c : Step A g) :
    spots A (hinge g)={rear g} := by
  have g1 := enough_room c.clear
  ext p
  rw [spots,mem_inter,mem_singleton]
  constructor
  · rintro ⟨m,t⟩
    obtain ⟨⟨y,i,h⟩,e⟩ := in_halo.mp t
    have d : p≠tip g := fun b => e (b.symm ▸ hinge_in _)
    have a : y ∈ (outlet g).area :=
      (mem_union.mp (hinge_cover g 0 i)).resolve_right (fun b =>
        g1 _ (mem_erase.mpr ⟨d,m⟩) _ b (.inr h.symm))
    have s : (outlet g).area ⊆ hinge g :=
      image_subset_image (show socket ⊆ elbow by decide +kernel)
    have q : p ∈ spots A (outlet g).area :=
      mem_inter.mpr ⟨m,in_halo.mpr ⟨⟨y,a,h⟩,fun t => e (s t)⟩⟩
    have r := c.bare
    unfold Bare at r
    rwa [r,mem_singleton] at q
  rintro rfl
  have t := c.mouth.step.1
  refine ⟨t,in_halo.mpr ⟨⟨_,hinge_in g,?_⟩,?_⟩⟩
  · rw [tip,rear,← g.action,← g.action]
    exact g.chart.adj (by unfold Adj;decide +kernel)
  · intro m
    obtain ⟨x,u,q⟩ := mem_image.mp m
    exact (show ((1,0) : Pt) ∉ elbow by decide +kernel) ((g.injective q) ▸ u)

theorem Step.joint_info (c : Step A g) :
    hinge g ∈ windows (A ∪ outer g (0+1)) ∧
      spots (A ∪ outer g (0+1)) (hinge g)={rear g,ahead g} := by
  have s : spots (A ∪ outer g (0+1)) (hinge g)={rear g,ahead g} := by
    rw [spots,union_inter_distrib_right]
    change spots A (hinge g) ∪ spots (outer g (0+1)) (hinge g)=_
    rw [c.old_spots,outer_spots,singleton_union]
  refine ⟨hinge_window _ ?_ s,s⟩
  rw [c.union]
  exact (hinge_cover g 0).trans (union_subset_union (c.site) (Subset.refl _))

end Radial
end Hex.Honey
