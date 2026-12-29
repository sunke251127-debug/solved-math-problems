import Patterns.AxisFlowDelayRamp

/-!
# A delay of width minus three for one gate

Convolving the ramp comparison with the remaining free
and bounded factors preserves the order.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

theorem order (hp : 5 ≤ p) :
    Precedes (gate p ⊛ hitRamp) (hitLag (p-3) hitRamp) := by
  intro i j hij
  by_cases hi : p-3 ≤ i
  · have hj := hi.trans hij
    rw [hitLag,hitLag,if_pos hi,if_pos hj,ramp_eval,ramp_eval,
      Nat.cast_sub hi,Nat.cast_sub hj,Nat.cast_sub (by omega : 3 ≤ p)]
    push_cast
    have hn : 0 ≤ (i:ℝ)-((p:ℝ)-3)+1 := by
      linarith only [show (p:ℝ) ≤ i+3 by exact_mod_cast (show p ≤ i+3 by omega)]
    have hx : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (Nat.cast_le.mpr hij)
    linarith only [mul_le_mul_of_nonneg_right (step hij p) hn,
      mul_le_mul_of_nonneg_right (base hp i) hx]
  rw [hitLag,if_neg hi,mul_zero]
  apply mul_nonneg (convolve_nn (gate_nn p) (boxes_nn 1 1 0) i)
  rw [hitLag]
  split
  · rw [ramp_eval]
    positivity
  exact le_rfl

theorem gate_order (hp : 5 ≤ p) (hs : 2 ≤ s) (q : ℕ) :
    Precedes (boxes p s (q+1)) (hitLag (p-3) (boxes p s q)) := by
  have he := ((power_base (by omega : 1 ≤ p) q).smooth (s-2)).keep (order hp)
  rw [Length.assoc,lag_left,ramp_pile,Nat.sub_add_cancel hs,power_pile] at he
  exact he

theorem single (hp : 5 ≤ p) (hs : 2 ≤ s) (q t : ℕ) :
    scoreRate p s (q+1) (p-3+t) ≤ scoreRate p s q t := by
  have hp' : 1 ≤ p := by omega
  have he := peak (gate_order hp hs q) (length_add_nn hp' 1) (p-3+t+2)
  rw [length_step_value,lag_right,show p-3+t+2=p-3+(t+2) by omega,
    lag_add,lag_add,length_step_value,mul_comm (boxes p (s+1) (q+1+1) (p-3+t))] at he
  rw [scoreRate,scoreRate,div_le_div_iff₀ (boxes_pos hp' _ _ _) (boxes_pos hp' _ _ _)]
  rw [show p-3+t+2=p-3+(t+2) by omega]
  exact he

end SlotDelay

end Patterns.Weighted.AxisFlow
