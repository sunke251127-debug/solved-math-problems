import Patterns.AxisFlowPivotExact
import Patterns.AxisFlowTransportShiftBound

/-!
# Excess positions after paired displacements

Delay two bounded parts by p−1 for each available pair. The
excess a is at most half the slot difference. When positive,
it also contributes to the denominator of the binomial ratio.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def spare (q u d : ℕ) : ℕ := u-1-(q+2*((3*d+1)/4))

theorem spare_twice (hu : u ≤ q+1+2*d) :
    2*spare q u d+(q+1) ≤ shiftTop q u := by
  unfold spare shiftTop
  omega

theorem PairFrame.spare_slots (F : PairFrame p k s r w i j) (hr : 2*i ≤ r) :
    let b := spare (r-2*i) (w-2*j) (i-j)
    b=0 ∨ r-i+1+b ≤ w-j := by
  have hj := F.lt
  have he := F.near
  dsimp only [spare]
  omega

theorem spare_rate (hp : 5 ≤ p) (hk : 4 ≤ k) (hs : k ≤ s)
    (hv : (p-2)*d+1+t ≤ v) (hu : u ≤ s+1) :
    scoreLift s*scoreRate p (s-1) (u-1) v ≤
      (1+(spare q u d:ℝ)/(k+1:ℝ))^2*scoreRate p s q t := by
  have hp' : 1 ≤ p := by omega
  apply (score_lift_rate hp' (by omega) (by omega : u-1 ≤ s) v).trans
  let a := spare q u d
  let b := (3*d+1)/4
  have ht : u-1 ≤ q+a+2*b := by unfold a b spare; omega
  have hh := score_rate_gates hp' s (u-1) (q+a+2*b-(u-1)) v
  rw [Nat.add_sub_of_le ht] at hh
  apply hh.trans
  have hn : (p-1)*b+t ≤ v := by
    have he := paired_slots hp d
    unfold b
    omega
  apply (score_rate_falls hp' s (q+a+2*b) hn).trans
  apply (score_rate_delays (by omega) (by omega) (q+a) t b).trans
  have hx := score_rate_square hp' hs (le_refl t) (Nat.le_add_right q a)
  rwa [Nat.cast_add,add_sub_cancel_left] at hx

end Patterns.Weighted.AxisFlow
