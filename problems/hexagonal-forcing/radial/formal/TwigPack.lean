import TwigReady
import TwigTile
import TwigPose

/-! Apply the conditional bound to all three sites. All geometry for the credit argument is expressed in the coordinate system of the parent. -/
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
variable {r u : Pose} {l : ℕ} {e f : Limb} {L : List Limb}

variable {Z Q : Finset Pt} {a b c : ℕ}

theorem freeAt.restrict (p : freeAt A g X) (s : B ⊆ A) (d : Y ⊆ X) :
    freeAt B g Y := by
  intro x m y n
  exact p _ (mem_sdiff.mpr ⟨s (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩) _ (d n)

theorem freeAt.more (p : freeAt A g X) (d : Apart B X) :
    freeAt (A ∪ B) g X := by
  intro x m
  obtain ⟨u,v⟩ := mem_sdiff.mp m
  exact (mem_union.mp u).elim (fun h => p x (mem_sdiff.mpr ⟨h,v⟩)) (d _)

noncomputable def unpack (g : Pose) (X : Finset Pt) := X.image g.chart.inverse.f

theorem Pipe.unpack (s : Pipe (attach g r) X n) : Pipe r (Radial.unpack g X) n := by
  have h := g.chart.inverse.branch_map s.branch
  rw [attach_area,attach_bit,← funext g.action,g.chart.unimage,recolour_twice] at h
  exact ⟨h,by rw [Radial.unpack,card_image_of_injective _ g.chart.inverse.inj,s.mass]⟩

def housing (g : Pose) := (outlet g).area ∪ head g

theorem housing_map (g : Pose) : (socket ∪ tile).image g.map=housing g := by
  rw [image_union]
  rfl

theorem freeAt.back (s : freeAt (housing g) (attach g r) X) :
    freeAt (socket ∪ tile) r (unpack g X) := by
  unfold freeAt at *
  rw [← housing_map,attach_area,← image_sdiff _ _ g.injective,← funext g.action] at s
  have h := carry_gap g.chart.inverse s
  rw [g.chart.unimage] at h
  exact h

structure Packed (X : Finset Pt) (L : List Plug) (n : ℕ) : Prop where
  rack : Rack socket X L (4*n)
  mass : X.card=35*n

theorem Packed.next {L : List Plug} (p : Packed X (outlet r::L) n)
    (s : Pipe r Y m) (d : freeAt (socket ∪ X) r Y)
    (a : ∀ q ∈ L, Apart (outlet r).area q.area) : Packed (X ∪ Y) L (n+m) := by
  have z := p.rack.add s.branch d a
  have h : Disjoint X Y := (disjoint_patch s.branch.clear d).mono_left subset_union_right
  exact ⟨by rwa [mul_add],by rw [card_union_of_disjoint h,p.mass,s.mass,mul_add]⟩

open Twig

def packCells (F X Y Z : Finset Pt) := F ∪ X ∪ Y ∪ Z

theorem local_pack (x : Pipe g0 X a) (y : Pipe g1 Y b) (z : Pipe g2 Z c)
    (px : freeAt (socket ∪ tile) g0 X) (py : freeAt (socket ∪ tile) g1 Y)
    (pz : freeAt (socket ∪ tile) g2 Z)
    (xy : Apart X Y) (xz : Apart X Z) (yz : Apart Y Z) :
    Packed (packCells tile X Y Z) [] (1+a+b+c) := by
  have h : Packed tile [outlet g0,outlet g1,outlet g2] 1 :=
    ⟨Twig.rack,RepeatTile.count⟩
  have p := h.next x px (by unfold Apart Adj;decide +kernel)
  have q := p.next y (by rw [← union_assoc];exact py.more xy)
    (by unfold Apart Adj;decide +kernel)
  exact q.next z (by rw [← union_assoc,← union_assoc];exact (pz.more xz).more yz) (by simp)

end Radial
end Hex.Honey
