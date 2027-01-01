import TwigAwning

/-! It suffices to check six separation conditions before any rotation or reflection. -/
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
open Twig
variable {Z X' Y' Z' : Finset Pt} {a b c : ℕ} {w : Limb}

structure LocalSpace (X Y Z : Finset Pt) : Prop where
  slot0 : freeAt (socket ∪ tile) g0 X
  slot1 : freeAt (socket ∪ tile) g1 Y
  slot2 : freeAt (socket ∪ tile) g2 Z
  xy : Apart X Y
  xz : Apart X Z
  yz : Apart Y Z

theorem freeAt.carry (s : freeAt (socket ∪ tile) r X) (g : Pose) :
    freeAt (housing g) (attach g r) (X.image g.map) := by
  rw [freeAt,← housing_map,attach_area,← image_sdiff _ _ g.injective,← funext g.action]
  exact carry_gap g.chart s

theorem LocalSpace.move (h : LocalSpace X Y Z) (g : Pose) :
    Space g (X.image g.map) (Y.image g.map) (Z.image g.map) := by
  refine ⟨h.slot0.carry g,h.slot1.carry g,h.slot2.carry g,?_,?_,?_⟩
  · rw [← funext g.action]
    exact carry_gap g.chart h.xy
  · rw [← funext g.action]
    exact carry_gap g.chart h.xz
  rw [← funext g.action]
  exact carry_gap g.chart h.yz

theorem attach_assoc (g r u : Pose) :
    attach g (attach r u)=attach (attach g r) u := by
  have a : g.map (r.map u.center)=(attach g r).map u.center := by
    rw [attach_map]
    rfl
  have b : ∀ e f : Bool, ∀ i j l : I,
      rotateTurn e i (rotateTurn f j l)=rotateTurn (xor e f) (rotateTurn e i j) l :=
    by decide +kernel
  unfold attach
  congr 1
  · exact b _ _ _ _ _
  exact (show ∀ e f h : Bool, xor e (xor f h)=xor (xor e f) h by decide) _ _ _

theorem mapped_head (g r : Pose) : (head r).image g.map=head (attach g r) := by
  rw [← one_step,← one_step,mapped_ray]

theorem mapped_awning (g r : Pose) (a b c : ℕ) :
    (awning r a b c).image g.map=awning (attach g r) a b c := by
  simp only [awning,packCells,image_union,mapped_head,mapped_ray,attach_assoc]

end Radial
end Hex.Honey
