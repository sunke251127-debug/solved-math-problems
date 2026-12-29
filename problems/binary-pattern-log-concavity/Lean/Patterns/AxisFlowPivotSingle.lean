import Patterns.AxisFlowPivotFiveOnly

/-!
# One gate of width five costs two length units

The convolution with the ramp is exactly five times the delayed ramp
from index three on. At index two its value is six. The excess at the
left end gives the same order after convolving with any smooth pile.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem ramp_five_tail (ht : 3 ≤ t) :
    (gate 5 ⊛ hitRamp) t = 5*hitLag 2 hitRamp t := by
  rcases eq_or_lt_of_le ht with rfl|h
  · norm_num [gate_eval,sum_range_succ,hitLag,ramp_eval]
  have h₄ : 4 ≤ t := h
  have h₃ : 3 ≤ t := by omega
  have h₂ : 2 ≤ t := by omega
  have h₁ : 1 ≤ t := by omega
  norm_num [gate_eval,sum_range_succ,hitLag,ramp_eval,h₁,h₂,h₃,h₄,
    Nat.cast_sub h₁,Nat.cast_sub h₂,Nat.cast_sub h₃,Nat.cast_sub h₄]
  ring

theorem ramp_five_order : Precedes (gate 5 ⊛ hitRamp) (hitLag 2 hitRamp) := by
  intro i j hij
  by_cases hi : 2 ≤ i
  · rcases eq_or_lt_of_le hij with rfl|h
    · exact le_rfl
    rw [ramp_five_tail (show 3 ≤ j by omega)]
    rcases eq_or_lt_of_le hi with rfl|h'
    · have hn := lag_nn (boxes_nn 1 1 0) 2 j
      have he : (gate 5 ⊛ hitRamp) 2=6 := by norm_num [gate_eval,sum_range_succ,ramp_eval]
      have hh : hitLag 2 hitRamp 2=1 := by norm_num [hitLag,ramp_eval]
      rw [he,hh]
      change 0 ≤ hitLag 2 hitRamp j at hn
      linarith only [hn]
    rw [ramp_five_tail h']
    exact le_of_eq (by ring)
  have hz : hitLag 2 hitRamp i=0 := if_neg hi
  rw [hz,mul_zero]
  exact mul_nonneg (convolve_nn (gate_nn 5) (boxes_nn 1 1 0) i)
    (lag_nn (boxes_nn 1 1 0) 2 j)

theorem boxes_five_delay (hs : 2 ≤ s) (q : ℕ) :
    Precedes (boxes 5 s (q+1)) (hitLag 2 (boxes 5 s q)) := by
  have he := ((power_base (by decide : 1 ≤ 5) q).smooth (s-2)).keep ramp_five_order
  rw [Length.assoc,lag_left,ramp_pile,Nat.sub_add_cancel hs,power_pile] at he
  exact he

end Patterns.Weighted.AxisFlow
