import TwigRays

/-! A finite reservation holds a stem followed by any three straight paths up to the indicated lengths. -/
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

theorem contained_ray (g : Pose) (h : a≤b) : ray g a ⊆ ray g b := by
  induction a generalizing g b with
  | zero => exact empty_subset _
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [next_ray,next_ray]
      exact union_subset_union (Subset.refl _) (ih _ (by omega))

def awning (g : Pose) (a b c : ℕ) :=
  packCells (head g) (ray (attach g g0) a) (ray (attach g g1) b) (ray (attach g g2) c)

theorem awning_permit (g : Pose) {i j l : ℕ} (p : i≤a) (q : j≤b) (s : l≤c) :
    Permit g (awning g a b c) (1+i+j+l)
      ((1+i+j+l) ::ₘ (pathSizes i + (pathSizes j + pathSizes l))) :=
  Permit.step (three_rays _ _ _ _) ((ray_permit _ _).enlarge (contained_ray _ p))
    ((ray_permit _ _).enlarge (contained_ray _ q))
    ((ray_permit _ _).enlarge (contained_ray _ s))

theorem awning_one (g : Pose) (a b c : ℕ) : Permit g (awning g a b c) 1 {1} :=
  Permit.one g first_part

end Radial
end Hex.Honey
