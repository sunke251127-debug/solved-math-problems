import TwigPermit

/-! Separation is inherited by subsets and by arbitrary oriented copies. Isolate finitely many exceptions to a linear separator when necessary. -/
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

theorem Screen.still (s : Screen A 0 B 0) : Apart A B := by
  have q := s.gap 1 1
  simpa only [column,ThreeArms.rise,image_empty,union_empty] using q

theorem fence (c : Screen (A \ K) 0 B 0) (d : Apart K B) : Apart A B := by
  intro x u y v
  by_cases h : x ∈ K
  · exact d x h y v
  exact c.still x (mem_sdiff.mpr ⟨u,h⟩) y v

theorem Screen.start (s : Screen A 0 (head g) (stride g)) (n : ℕ) :
    Apart A (ray g n) := by
  have z := s.gap 1 n
  rw [show column A 0 1=A by simp [column,ThreeArms.rise]] at z
  exact z

theorem mapped_ray (g r : Pose) (n : ℕ) :
    (ray r n).image g.map=ray (attach g r) n := by
  rw [← ray_map,← ray_map,image_image,attach_map]

theorem next_ray (g : Pose) (n : ℕ) :
    ray g (n+1)=head g ∪ ray (attach g g0) n := by
  rw [← mapped_ray,← ray_map,← ray_map,column,image_union]
  rfl

theorem ray_avoid (g : Pose) (s : Screen ((socket ∪ tile) \ (outlet r).area) 0
    (head r) (stride r)) (n : ℕ) : freeAt (housing g) (attach g r) (ray (attach g r) n) := by
  rw [freeAt,← housing_map,attach_area,← image_sdiff _ _ g.injective,
    ← mapped_ray,← funext g.action]
  exact carry_gap g.chart (s.start n)

theorem ray_divide (g : Pose) (s : Screen (head r) (stride r) (head u) (stride u))
    (n m : ℕ) : Apart (ray (attach g r) n) (ray (attach g u) m) := by
  rw [← mapped_ray,← mapped_ray,← funext g.action]
  exact carry_gap g.chart (s.gap n m)

end Radial
end Hex.Honey
