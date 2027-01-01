import GaugeRepeat
import GaugeOnce

/-! Exact budget with repetitions and the parity forms of the price. -/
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
theorem with_repeats (p : Shores.Five.Valid x y z) (s : n=total x y z) :
    (∃ (P : Finset ℕ) (q : ℕ → ℕ), Protect n x y z P q r e ∧ P.card≤b) ↔
    price (x+z-1) (r+2*e+1)≤b := by
  constructor
  · rintro ⟨P,q,a,c⟩
    exact (protect_cost p s a).trans c
  intro a
  have l := enough p
  obtain ⟨i,u⟩ := card_pos.mp (show 0<(indices x z).card by omega)
  obtain ⟨P,g,t⟩ := copies (r:=r) (e:=e) p s (schedule_works _ _ i)
  rw [schedule_cost l u,indices_card] at t
  exact ⟨P,repeatBin,g,t.le.trans a⟩

theorem even_price (b : 2≤x) (t : ℕ) : price x (2*t)=x*t := by
  unfold price upperHalf
  rw [show (2*t+1)/2=t by omega,← add_mul,show 2+(x-2)=x by omega]

theorem odd_price (b : 2≤x) (t : ℕ) : price x (2*t+1)+1=x*(t+1) := by
  unfold price upperHalf
  rw [show (2*t+1+1)/2=t+1 by omega]
  have g := congrArg (· * (t+1)) (show 2+(x-2)=x by omega)
  dsimp at g
  rw [add_mul] at g
  omega

end Forests
end Hex.Honey
