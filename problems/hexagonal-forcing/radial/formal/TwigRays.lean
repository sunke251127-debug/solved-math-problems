import TwigScreen

/-! A 35-cell piece admits three rays of simultaneously arbitrary lengths. All six linear certificates refer to one canonical orientation. -/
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

theorem three_rays (g : Pose) (a b c : ℕ) :
    Space g (ray (attach g g0) a) (ray (attach g g1) b) (ray (attach g g2) c) := by
  constructor
  · apply ray_avoid
    refine ⟨(-1,0),11,13,1,?_⟩
    decide +kernel
  · apply ray_avoid
    refine ⟨(1,3),11,15,3,?_⟩
    decide +kernel
  · apply ray_avoid
    refine ⟨(-1,-1),6,8,1,?_⟩
    decide +kernel
  · apply ray_divide
    refine ⟨(1,1),-7,-1,1,?_⟩
    decide +kernel
  · apply ray_divide
    refine ⟨(0,-1),-4,-2,1,?_⟩
    decide +kernel
  · apply ray_divide
    refine ⟨(0,-1),-8,-2,1,?_⟩
    decide +kernel

def pathSizes : ℕ → Multiset ℕ
  | 0 => 0
  | i+1 => (i+1) ::ₘ pathSizes i

theorem ray_permit (g : Pose) (a : ℕ) : Permit g (ray g a) a (pathSizes a) := by
  induction a generalizing g with
  | zero => exact Permit.nil _ _
  | succ a ih =>
    have q := Permit.step (three_rays g a 0 0) (ih _)
      (Permit.nil _ _) (Permit.nil _ _)
    rw [next_ray,pathSizes]
    simpa only [packCells,show ∀ h, ray h 0=∅ from fun _ => rfl,union_empty,add_zero,
      Nat.add_comm 1 a] using q

end Radial
end Hex.Honey
