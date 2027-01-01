import GaugeTree

/-! Exact advantage of observing previous replies. A single erasure never reduces the value of a preassigned list relative to an adaptive strategy. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
open Radial
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)}
  {h i j x y z u v w k n : ℕ} {D E : World}
variable {R S U V : Multiset ℕ} {K : Rows} {a b c d e m : ℕ}
open Channel
variable {P J L : Finset ℕ} {q : ℕ → ℕ} {r t : ℕ}
variable {f g : ℕ → ℕ}
theorem saving (g : 2≤b) (r e : ℕ) :
    price b (r+2*e+1)+1=b*(e+1)+r+(b-2)*(r/2) := by
  have w := congrArg (· * (e+1)) (show 2+(b-2)=b by omega)
  dsimp at w
  rw [add_mul] at w
  rw [price,show upperHalf (r+2*e+1)=e+1+r/2 by unfold upperHalf;omega,mul_add]
  omega

theorem saved_budget (p : Shores.Five.Valid x y z) (s : n=total x y z) :
    Search (packets n x y z) b (fun _ => e+1) r ↔
    ∃ (P : Finset ℕ) (q : ℕ → ℕ), Protect n x y z P q r e ∧
      P.card≤b+(x+z-3)*(r/2) := by
  rw [adaptive p s,with_repeats p s]
  have m := enough p
  rw [indices_card] at m
  have w := saving m r e
  rw [show x+z-1-2=x+z-3 by omega] at w
  omega

end Forests
end Hex.Honey
