import RadialPulse
import RadialReport
import FiveAlgebra

/-! The correction is an explicit multiset. Attach the last internal pair to recover the branch expression from the five-arm model. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}

open Shores.Five

def trail (h : ℕ) : ℕ → Multiset ℕ
  | 0 => {0}
  | i+1 => trail h i + Multiset.replicate 6 0 +
      binary h (22+35*i) + binary h (35*(i+1))

theorem trail_count (h m n : ℕ) :
    query m (trail h n)=pulse h (unitHit m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trail,query_add,query_add,query_add,query_private,ih,pulse]
    rfl

theorem pulse_silent (h n : ℕ) (r : Multiset ℕ) : pulse h (three r) n=0 := by
  induction n with
  | zero => exact silent_single _ _
  | succ n ih => simp only [pulse,ih,twin,silent_single,silent_pair,mul_zero,add_zero]

theorem trail_finish (h n : ℕ) :
    trail h n+binary h (22+35*n) =
      Multiset.replicate (1+6*n) 0 + branch h (n+1) := by
  induction n with
  | zero => simp [trail,branch]
  | succ n ih =>
    rw [trail,show 1+6*(n+1)=(1+6*n)+6 by omega,Multiset.replicate_add,
      branch,if_neg (Nat.succ_ne_zero _)]
    rw [show trail h n+Multiset.replicate 6 0+binary h (22+35*n) =
          trail h n+binary h (22+35*n)+Multiset.replicate 6 0 by ac_rfl,ih]
    ac_rfl

end Radial
end Hex.Honey
