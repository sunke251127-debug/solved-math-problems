import CombRows

/-! An inductive comb with arbitrary trunk length and independent lengths on both flanks at every step. There is no lower limit on the spacing between successive forks. -/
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

theorem onward_image (g : Pose) (a b n : ℕ) :
    (onward a b n).image g.map=combZone (attach g g0) a b n := by
  rw [onward,combZone,attach_map,← image_image]
  rfl

theorem space_comb (g : Pose) (a b n : ℕ) :
    Space g (combZone (attach g g0) a b n) (ray (attach g g1) a) (ray (attach g g2) b) := by
  have h := (local_rows a b n).move g
  rw [onward_image,mapped_ray,mapped_ray] at h
  exact h

theorem comb_next (g : Pose) (a b n : ℕ) :
    combZone g a b (n+1)=packCells (head g) (combZone (attach g g0) a b n)
      (ray (attach g g1) a) (ray (attach g g2) b) := by
  have h : spine a b (n+1)=teeth a b ∪ onward a b n := rfl
  rw [combZone,h,teeth,image_union,image_union,image_union,onward_image,mapped_ray,mapped_ray]
  unfold head packCells
  ac_rfl

inductive Comb (a b : ℕ) : ℕ → Multiset ℕ → Prop
  | empty : Comb a b 0 0
  | step {i j n T} (d : i≤a) (e : j≤b) (c : Comb a b n T) :
      Comb a b (1+n+i+j) ((1+n+i+j) ::ₘ (T+(pathSizes i+pathSizes j)))

variable {T : Multiset ℕ}

theorem Comb.permit (p : Comb a b n T) (g : Pose) (d : n≤m) :
    Permit g (combZone g a b m) n T := by
  induction p generalizing g m with
  | empty => exact Permit.nil _ _
  | @step i j n T u v _ ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [comb_next]
      exact Permit.step (space_comb _ _ _ _) (ih _ (by omega))
        ((ray_permit _ _).enlarge (contained_ray _ u))
        ((ray_permit _ _).enlarge (contained_ray _ v))

theorem Comb.straight (a b n : ℕ) : Comb a b n (pathSizes n) := by
  induction n with
  | zero => exact Comb.empty
  | succ n ih =>
    have d := Comb.step (Nat.zero_le a) (Nat.zero_le b) ih
    rw [pathSizes]
    simpa only [pathSizes,add_zero,Nat.add_comm 1 n] using d

theorem Comb.extend (p : Comb a b n T) : Comb a b (n+1) ((n+1) ::ₘ T) := by
  simpa only [pathSizes,add_zero,Nat.add_comm 1 n] using
    Comb.step (Nat.zero_le a) (Nat.zero_le b) p

end Radial
end Hex.Honey
