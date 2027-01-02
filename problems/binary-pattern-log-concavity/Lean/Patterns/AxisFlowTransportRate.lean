import Patterns.AxisFlowTransportAdvance

/-!
# The ratio of counts before and after adding a score

The numerator has two additional available positions. This cost
is included in the added kernel, allowing both the monotonicity
in length and the comparison of two inputs to use the same order.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def scoreRate (p s q t : ℕ) : ℝ :=
  boxes p s q (t+2)/boxes p (s+1) (q+1) t

theorem score_rate_pos (hp : 1 ≤ p) (s q t : ℕ) : 0 < scoreRate p s q t :=
  div_pos (boxes_pos hp _ _ _) (boxes_pos hp _ _ _)

theorem length_add_one (p s q : ℕ) :
    lengthAdd p 1 ⊛ boxes p s q = hitLag 2 (boxes p (s+1) (q+1)) := by
  rw [lengthAdd,lag_left,Length.assoc,power_boxes,← boxes_sum]

theorem length_step_value (p s q t : ℕ) :
    (lengthAdd p 1 ⊛ boxes p s q) (t+2) = boxes p (s+1) (q+1) t := by
  rw [length_add_one,Nat.add_comm t 2,lag_add]

theorem score_rate_falls (hp : 1 ≤ p) (s q : ℕ) : Antitone (scoreRate p s q) := by
  intro i j hij
  have he := (boxes_base hp s q).before (length_add_nn hp 1) (i+2) (j+2) (by omega)
  rw [length_step_value,length_step_value] at he
  rwa [scoreRate,scoreRate,div_le_div_iff₀ (boxes_pos hp _ _ _) (boxes_pos hp _ _ _)]

theorem score_rate_order (hp : 1 ≤ p) (ho : Precedes (boxes p s q) (boxes p u w)) (t : ℕ) :
    scoreRate p s q t ≤ scoreRate p u w t := by
  have he := peak ho (length_add_nn hp 1) (t+2)
  rw [length_step_value,length_step_value,mul_comm (boxes p (s+1) (q+1) t)] at he
  rwa [scoreRate,scoreRate,div_le_div_iff₀ (boxes_pos hp _ _ _) (boxes_pos hp _ _ _)]

theorem score_rate_gates (hp : 1 ≤ p) (s q d t : ℕ) :
    scoreRate p s q t ≤ scoreRate p s (q+d) t := by
  apply score_rate_order hp
  rw [← power_boxes]
  exact (boxes_base hp s q).before (power_base hp d).nn

end Patterns.Weighted.AxisFlow
