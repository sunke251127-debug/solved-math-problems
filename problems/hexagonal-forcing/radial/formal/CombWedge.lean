import CombShape

/-! Growth allowance at depth i is i on either flank. The bounding sets expand only after descending the trunk. -/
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
open Twig
variable {Z : Finset Pt} {a b c p₀ : ℕ} {v w : Pt} {r : Pose}

def flare : ℕ → ℕ → Finset Pt
  | _,0 => ∅
  | q,n+1 => teeth q q ∪ ThreeArms.rise pitch (flare (q+1) n)

def wedge (g : Pose) (q n : ℕ) := (flare q n).image g.map

theorem flare_inside {q : ℕ} (d : q+n≤a) :
    flare q n ⊆ spine a a n := by
  induction n generalizing q with
  | zero => exact empty_subset _
  | succ n ih =>
    rw [flare,show spine a a (n+1)=teeth a a ∪ ThreeArms.rise pitch (spine a a n)
      from rfl]
    have u : q≤a := by omega
    exact union_subset_union
      (union_subset_union (union_subset_union (Subset.refl _) (contained_ray _ u))
        (contained_ray _ u)) (image_subset_image (ih (q:=q+1) (by omega)))

theorem front_image (g : Pose) (q n : ℕ) :
    (ThreeArms.rise pitch (flare q n)).image g.map=wedge (attach g g0) q n := by
  rw [wedge,attach_map,← image_image]
  rfl

theorem wedge_next (g : Pose) (q n : ℕ) :
    wedge g q (n+1)=packCells (head g) (wedge (attach g g0) (q+1) n)
      (ray (attach g g1) q) (ray (attach g g2) q) := by
  rw [wedge,flare,teeth,image_union,image_union,image_union,front_image,mapped_ray,mapped_ray]
  unfold head packCells
  ac_rfl

theorem wedge_shift (g : Pose) (q n : ℕ) :
    wedge (attach g g0) q n=ThreeArms.rise (stride g) (wedge g q n) := by
  rw [← front_image,wedge,ThreeArms.rise,ThreeArms.rise,image_image,image_image]
  exact congrArg (fun f => (flare q n).image f) (funext (carry g pitch))

theorem wedge_room (g : Pose) (q n : ℕ) :
    Space g (wedge (attach g g0) (q+1) n)
      (ray (attach g g1) q) (ray (attach g g2) q) := by
  let a := q+1+n
  have d : q≤a := by unfold a;omega
  exact (space_comb g a a n).smaller
    (image_subset_image (flare_inside (le_refl a))) (contained_ray _ d) (contained_ray _ d)

end Radial
end Hex.Honey
