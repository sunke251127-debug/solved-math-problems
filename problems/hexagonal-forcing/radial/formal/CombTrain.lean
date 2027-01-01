import CombWedge

/-! The allowed length on each side increases by one at each step along the trunk. Any individual side can be empty. -/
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

inductive Train : ℕ → ℕ → Multiset ℕ → Prop
  | empty (q) : Train q 0 0
  | step {q i j n T} (d : i≤q) (e : j≤q) (c : Train (q+1) n T) :
      Train q (1+n+i+j) ((1+n+i+j) ::ₘ (T+(pathSizes i+pathSizes j)))

variable {T : Multiset ℕ} {d : ℕ}

theorem Train.permit (p : Train d n T) (g : Pose) (z : n≤m) :
    Permit g (wedge g d m) n T := by
  induction p generalizing g m with
  | empty => exact Permit.nil _ _
  | @step q i j n T u v _ ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [wedge_next]
      exact Permit.step (wedge_room _ _ _) (ih _ (by omega))
        ((ray_permit _ _).enlarge (contained_ray _ u))
        ((ray_permit _ _).enlarge (contained_ray _ v))

theorem Train.extend (p : Train (d+1) n T) : Train d (n+1) ((n+1) ::ₘ T) := by
  simpa only [pathSizes,add_zero,Nat.add_comm 1 n] using
    Train.step (Nat.zero_le d) (Nat.zero_le d) p

theorem Comb.train (p : Comb a b n T) (h : a≤d) (v : b≤d) :
    Train d n T := by
  induction p generalizing d with
  | empty => exact Train.empty _
  | step u w _ ih => exact Train.step (u.trans h) (w.trans v) (ih (by omega) (by omega))

theorem Train.straight (d n : ℕ) : Train d n (pathSizes n) :=
  (Comb.straight d d n).train (le_refl _) (le_refl _)

theorem Train.later (p : Train d n T) (v : d≤m) : Train m n T := by
  induction p generalizing m with
  | empty => exact Train.empty _
  | step u w _ ih => exact Train.step (u.trans v) (w.trans v) (ih (by omega))

end Radial
end Hex.Honey
