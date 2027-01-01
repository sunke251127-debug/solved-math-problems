import RadialDock
import HarborSeam

/-! The only changed window at an attachment is a four-cell terminal with one contact on each bank. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {G : List Pose}

def elbow : Finset Pt := {(0,0),(0,1),(-1,0),(-2,1)}
def hinge (g : Pose) := elbow.image g.map
def ahead (g : Pose) := g.map (-2,0)
abbrev half : Pose := ⟨0,2,false⟩

theorem hinge_in (g : Pose) : tip g ∈ hinge g :=
  mem_image_of_mem g.map (show (0 : Pt) ∈ elbow by decide +kernel)

theorem hinge_cover (g : Pose) (n : ℕ) :
    hinge g ⊆ (outlet g).area ∪ ray g (n+1) := by
  have e : elbow ⊆ socket ∪ tile := by decide +kernel
  rw [← ray_map,column]
  unfold hinge
  have r := image_subset_image (f:=g.map) e
  rw [image_union] at r
  exact r.trans (union_subset_union (Subset.refl _) (image_subset_image subset_union_left))

theorem hinge_window (g : Pose) (a : hinge g ⊆ A)
    (e : spots A (hinge g)={rear g,ahead g}) : hinge g ∈ windows A := by
  refine win.mpr ⟨bridgePiece,by decide +kernel,a,_,g.chart.comp half.chart,?_,?_⟩
  · have t : elbow=bridgePiece.1.toFinset.image half.map := by decide +kernel
    change elbow.image g.map=bridgePiece.1.toFinset.image (g.chart.f ∘ half.chart.f)
    rw [t,image_image,funext g.action,funext half.action]
  have t : ({(1,0),(-2,0)} : Finset Pt)=bridgePiece.2.toFinset.image half.map := by decide +kernel
  rw [e]
  change _=bridgePiece.2.toFinset.image (g.chart.f ∘ half.chart.f)
  rw [funext g.action,funext half.action,← image_image,← t,image_insert,image_singleton]
  rfl

theorem elbow_spots (n : ℕ) :
    spots (insert 0 (column tile pitch (n+1))) elbow={(-2,0)} := by
  have h : spots (insert 0 tile) elbow={(-2,0)} := by decide +kernel
  have d := RepeatTile.clear.gap n
  rw [← lift_column] at d
  have s : elbow ⊆ (socket ∪ tile) \ ThreeArms.rise pitch socket := by decide +kernel
  rw [← h,column]
  ext p
  simp only [spots,mem_inter,mem_insert,mem_union]
  refine and_congr_left fun r => ⟨?_,fun t => t.imp_right Or.inl⟩
  rintro (t|t|t)
  · exact .inl t
  · exact .inr t
  obtain ⟨x,w,b⟩ := (in_halo.mp r).1
  exact (d _ (s w) _ t (.inr b)).elim

theorem outer_spots (g : Pose) (n : ℕ) : spots (outer g (n+1)) (hinge g)={ahead g} := by
  rw [← outer_map,hinge,← funext g.action,spots_image,elbow_spots,image_singleton,g.action]
  rfl

theorem Plan.old_spots (c : Plan A (g::G) k) (r : Bare A g) (n : ℕ) :
    spots A (hinge g)={rear g} := by
  have g1 := enough_room (c.clear g List.mem_cons_self (n+1))
  ext p
  rw [spots,mem_inter,mem_singleton]
  constructor
  · rintro ⟨m,t⟩
    obtain ⟨⟨y,i,h⟩,e⟩ := in_halo.mp t
    have d : p≠tip g := fun b => e (b.symm ▸ hinge_in _)
    have a : y ∈ (outlet g).area :=
      (mem_union.mp (hinge_cover g n i)).resolve_right (fun b =>
        g1 _ (mem_erase.mpr ⟨d,m⟩) _ b (.inr h.symm))
    have s : (outlet g).area ⊆ hinge g :=
      image_subset_image (show socket ⊆ elbow by decide +kernel)
    have q : p ∈ spots A (outlet g).area :=
      mem_inter.mpr ⟨m,in_halo.mpr ⟨⟨y,a,h⟩,fun t => e (s t)⟩⟩
    unfold Bare at r
    rwa [r,mem_singleton] at q
  rintro rfl
  have t := (c.bare List.mem_cons_self r).step.1
  refine ⟨t,in_halo.mpr ⟨⟨_,hinge_in g,?_⟩,?_⟩⟩
  · rw [tip,rear,← g.action,← g.action]
    exact g.chart.adj (by unfold Adj;decide +kernel)
  · intro m
    obtain ⟨x,u,q⟩ := mem_image.mp m
    exact (show ((1,0) : Pt) ∉ elbow by decide +kernel) ((g.injective q) ▸ u)

theorem Plan.joint_info (c : Plan A (g::G) k) (r : Bare A g) (n : ℕ) :
    hinge g ∈ windows (A ∪ outer g (n+1)) ∧
      spots (A ∪ outer g (n+1)) (hinge g)={rear g,ahead g} := by
  have s : spots (A ∪ outer g (n+1)) (hinge g)={rear g,ahead g} := by
    rw [spots,union_inter_distrib_right]
    change spots A (hinge g) ∪ spots (outer g (n+1)) (hinge g)=_
    rw [c.old_spots r n,outer_spots,singleton_union]
  refine ⟨hinge_window _ ?_ s,s⟩
  rw [c.union]
  exact (hinge_cover g n).trans (union_subset_union (c.sub List.mem_cons_self) (Subset.refl _))

end Radial
end Hex.Honey
