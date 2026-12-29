import Patterns.AxisFlowOctForward

/-!
# A ramp with one bounded slot

The sum of shifted ramps grows by at most the width per step.
Pairing reflected indices gives a linear lower bound at the
same slope, with a delay of the width minus three.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

theorem step (hij : i ≤ j) (p : ℕ) :
    (gate p ⊛ hitRamp) j ≤ (gate p ⊛ hitRamp) i+p*((j:ℝ)-i) := by
  have h : (i:ℝ) ≤ j := by exact_mod_cast hij
  rw [gate_eval,gate_eval]
  have he (a : ℕ) :
      (if a ≤ j then hitRamp (j-a) else 0) ≤
        (if a ≤ i then hitRamp (i-a) else 0)+((j:ℝ)-i) := by
    by_cases ha : a ≤ i
    · rw [if_pos ha,if_pos (ha.trans hij),ramp_eval,ramp_eval,
        Nat.cast_sub ha,Nat.cast_sub (ha.trans hij)]
      linarith
    rw [if_neg ha]
    split
    · rename_i hu
      rw [ramp_eval,Nat.cast_sub hu]
      linarith only [show (i:ℝ)+1 ≤ a by exact_mod_cast (show i+1 ≤ a by omega)]
    linarith
  have hh := sum_le_sum (s:=range p) fun a _ => he a
  simpa only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] using hh

theorem base (hp : 5 ≤ p) (i : ℕ) :
    (p:ℝ)*(i-(p:ℝ)+4) ≤ (gate p ⊛ hitRamp) i := by
  rw [gate_eval]
  let F (a : ℕ) := if a ≤ i then hitRamp (i-a) else 0
  have he (a : ℕ) : (i:ℝ)+1-a ≤ F a := by
    unfold F
    split
    · rename_i h
      rw [ramp_eval,Nat.cast_sub h]
      linarith
    · linarith only [show (i:ℝ)+1 ≤ a by exact_mod_cast (show i+1 ≤ a by omega)]
  have hh (a) (ha : a ∈ range p) :
      2*((i:ℝ)-p+4) ≤ F (p-1-a)+F a := by
    have h := he (p-1-a)
    rw [Nat.cast_sub (show a ≤ p-1 by have := mem_range.mp ha; omega),
      Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at h
    linarith only [h,he a,show 5 ≤ (p:ℝ) by exact_mod_cast hp]
  have hx := sum_le_sum hh
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_range_reflect] at hx
  change (p:ℝ)*(i-(p:ℝ)+4) ≤ ∑ a ∈ range p, F a
  linarith only [hx]

end SlotDelay

end Patterns.Weighted.AxisFlow
