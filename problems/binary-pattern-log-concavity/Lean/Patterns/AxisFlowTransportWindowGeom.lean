import Patterns.AxisFlowTransportWindowPeel

/-!
# A geometric lower estimate for the triangular sum

Log concavity bounds every earlier quotient by the last
quotient. This gives a one-variable estimate for all lengths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def windowGeometric (h : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range h, ((i:ℝ)+1)*x^i

def windowCost (p : ℕ) : ℝ :=
  if p=5 then 13/10 else if p=6 then 7/5 else 3/2

theorem window_cost_pos (p : ℕ) : 0 < windowCost p := by
  unfold windowCost
  split
  · norm_num
  split <;> norm_num

theorem box_ratio_power (hp : 1 ≤ p) (s q : ℕ) (hb : b+d ≤ t) :
    boxes p s q b ≤ boxRatio p s q t^d*boxes p s q (b+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    apply le_trans (ih (by omega))
    have he := box_ratio_mono hp s q (show b+d+1 ≤ t by omega)
    have hw := mul_le_mul_of_nonneg_right he (boxes_nn p s q (b+d+1))
    rw [box_ratio_mul hp,prior] at hw
    rw [pow_succ,mul_assoc,← Nat.add_assoc]
    exact mul_le_mul_of_nonneg_left hw (pow_nonneg (box_ratio_nonneg hp _ _ _) _)

theorem window_geometric (hp : 1 ≤ p) (s q : ℕ) (hb : b+d=t) :
    boxes p s q b*windowGeometric (d+1) (boxRatio p s q t) ≤
      boxRatio p s q t^d*windowRamp (d+1) (boxes p s q) t := by
  rw [windowGeometric,windowRamp,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' : i ≤ d := by simpa using mem_range.mp hi
  have he := box_ratio_power hp s q (by omega : b+(d-i) ≤ t)
  rw [hitLag,if_pos (by omega : i ≤ t),show t-i=b+(d-i) by omega]
  rw [mul_left_comm (boxes p s q b),mul_left_comm (boxRatio p s q t^d)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := mul_le_mul_of_nonneg_right he
    (pow_nonneg (box_ratio_nonneg hp s q t) i)
  rwa [mul_right_comm (boxRatio p s q t^(d-i)),← pow_add,Nat.sub_add_cancel hi'] at hh

end Patterns.Weighted.AxisFlow
