import Patterns.AxisFlowDelayOrder

/-!
# Three gates for every two additional hits

One single gate and one pair require a total displacement
of exactly twice the width minus four. The final unit
pays for a pair when the difference in hits is odd.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

def gates (d : ℕ) := 2*d-d/2

theorem triple (hp : 5 ≤ p) (hs : 2 ≤ s) (q t d : ℕ) :
    scoreRate p s (q+gates d) ((p-2)*d+1+t) ≤ scoreRate p s q t := by
  induction d using Nat.twoStepInduction with
  | zero =>
    rw [Nat.mul_zero,show q+gates 0=q by simp [gates]]
    exact score_rate_falls (by omega : 1 ≤ p) s q (by omega)
  | one =>
    rw [Nat.mul_one,show p-2+1=p-1 by omega]
    exact score_rate_delayed (by omega) hs _ _
  | more d ih _ =>
    rw [show q+gates (d+2)=q+gates d+2+1 by unfold gates; omega,
      show (p-2)*(d+2)+1+t=p-3+(p-1+((p-2)*d+1+t)) by rw [Nat.mul_add]; omega]
    exact (single hp hs _ _).trans ((score_rate_delayed (by omega) hs _ _).trans ih)

def spare (q u d : ℕ) : ℕ := u-1-(q+gates d)

theorem four_spare (hu : u ≤ q+1+2*d) :
    4*spare q u d+(q+1) ≤ shiftTop q u := by
  unfold spare gates shiftTop
  omega

theorem slots (F : PairFrame p k s r w i j) (hr : 2*i ≤ r) :
    let b := spare (r-2*i) (w-2*j) (i-j)
    b=0 ∨ r-i+1+b ≤ w-j := by
  have hj := F.lt
  have he := F.near
  dsimp only [spare,gates]
  omega

end SlotDelay

end Patterns.Weighted.AxisFlow
