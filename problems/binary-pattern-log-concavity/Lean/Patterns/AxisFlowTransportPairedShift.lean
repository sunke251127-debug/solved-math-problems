import Patterns.AxisFlowTransportSmallWide

/-!
# Trading two bounded parts for a displacement

Compare the score rates at indices separated by p−1. The order of the
convolution square after two free parts is exactly the order needed
before convolving by the kernel for one more score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem boxes_pair_delay (hp : 2 ≤ p) (hs : 2 ≤ s) (q : ℕ) :
    Precedes (boxes p s (q+2)) (hitLag (p-1) (boxes p s q)) := by
  have he := (power_base (show 1 ≤ p by omega) q).square_order (p-2) (s-2)
  rw [Nat.sub_add_cancel hs,power_pile,hitSquare,Nat.sub_add_cancel hp,
    Length.assoc,show p-2+1=p-1 by omega] at he
  exact he

theorem score_rate_delayed (hp : 2 ≤ p) (hs : 2 ≤ s) (q t : ℕ) :
    scoreRate p s (q+2) (p-1+t) ≤ scoreRate p s q t := by
  have hp' : 1 ≤ p := by omega
  have he := peak (boxes_pair_delay hp hs q) (length_add_nn hp' 1) (p-1+t+2)
  rw [length_step_value,lag_right,show p-1+t+2=p-1+(t+2) by omega,
    lag_add,lag_add,length_step_value,mul_comm (boxes p (s+1) (q+2+1) (p-1+t))] at he
  rw [scoreRate,scoreRate,div_le_div_iff₀ (boxes_pos hp' _ _ _) (boxes_pos hp' _ _ _)]
  rw [show p-1+t+2=p-1+(t+2) by omega]
  exact he

theorem score_rate_delays (hp : 2 ≤ p) (hs : 2 ≤ s) (q t b : ℕ) :
    scoreRate p s (q+2*b) ((p-1)*b+t) ≤ scoreRate p s q t := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ 2 b,Nat.mul_succ (p-1) b,← Nat.add_assoc q,
      show (p-1)*b+(p-1)+t=p-1+((p-1)*b+t) by omega]
    exact (score_rate_delayed hp hs _ _).trans ih

end Patterns.Weighted.AxisFlow
