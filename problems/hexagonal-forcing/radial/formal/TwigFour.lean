import TwigLocal
import TwigParent

/-! One seven-piece reservation realizes every rooted subtree histogram of orders one through four. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 24000000

set_option maxRecDepth 20000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}
variable {r u : Pose} {l : ℕ} {e f : Limb} {L : List Limb}
open Twig
variable {Z X' Y' Z' : Finset Pt} {a b c : ℕ} {w : Limb}

def canopy (g : Pose) := packCells (head g) (awning (attach g g0) 2 1 0)
  (head (attach g g1)) (head (attach g g2))

theorem local_canopy : LocalSpace (awning g0 2 1 0) (head g1) (head g2) := by
  constructor
  · apply Screen.still
    refine ⟨(-1,0),11,13,1,?_⟩
    decide +kernel
  · apply Screen.still
    refine ⟨(1,3),11,15,3,?_⟩
    decide +kernel
  · apply Screen.still
    refine ⟨(-1,-1),6,8,1,?_⟩
    decide +kernel
  · apply Apart.symm
    apply Screen.still
    refine ⟨(-2,-1),16,20,2,?_⟩
    decide +kernel
  · apply Apart.symm
    apply Screen.still
    refine ⟨(0,1),2,4,1,?_⟩
    decide +kernel
  · apply Apart.symm
    apply Screen.still
    refine ⟨(0,1),2,8,1,?_⟩
    decide +kernel

theorem offers4 (g : Pose) : Offers ⟨g,canopy g⟩ 4 := by
  have e := local_canopy.move g
  rw [mapped_awning,mapped_head,mapped_head] at e
  exact promote e (serves4 (offers3 _ 1 0 (by decide)) (offers_head _ (Subset.refl _))
    (offers_head _ (Subset.refl _)))

end Radial
end Hex.Honey
