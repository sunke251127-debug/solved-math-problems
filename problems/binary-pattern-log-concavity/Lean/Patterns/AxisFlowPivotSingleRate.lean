import Patterns.AxisFlowPivotSingle

/-!
# Iteration of the width-five displacement

A single gate can be removed for every two units of delay. This
avoids rounding the count of removable gates down to an even number.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_delayed (hs : 2 ≤ s) (q t : ℕ) :
    scoreRate 5 s (q+1) (2+t) ≤ scoreRate 5 s q t := by
  have hp : 1 ≤ 5 := by decide
  have he := peak (boxes_five_delay hs q) (length_add_nn hp 1) (2+t+2)
  rw [length_step_value,lag_right,show 2+t+2=2+(t+2) by omega,
    lag_add,lag_add,length_step_value,mul_comm (boxes 5 (s+1) (q+1+1) (2+t))] at he
  rw [scoreRate,scoreRate,div_le_div_iff₀ (boxes_pos hp _ _ _) (boxes_pos hp _ _ _)]
  rw [show 2+t+2=2+(t+2) by omega]
  exact he

theorem five_delays (hs : 2 ≤ s) (q t b : ℕ) :
    scoreRate 5 s (q+b) (2*b+t) ≤ scoreRate 5 s q t := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ 2 b,← Nat.add_assoc q,show 2*b+2+t=2+(2*b+t) by omega]
    exact (five_delayed hs _ _).trans ih

def fiveSpare (q u d : ℕ) := u-1-(q+(3*d+1)/2)

theorem PairFrame.five_spare (F : PairFrame 5 k s r w i j) (hr : 2*i ≤ r) :
    let b := fiveSpare (r-2*i) (w-2*j) (i-j)
    b=0 ∨ r-i+1+2*b ≤ w-j := by
  have hj := F.lt
  have he := F.near
  have he' := F.near'
  dsimp only [fiveSpare]
  omega

end Patterns.Weighted.AxisFlow
