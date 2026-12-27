import Patterns.AxisFlowStairAverage

/-!
# Replacing two ordinary steps by a dimer

Combine the adjacent-minor bound with the quadratic
average. No division by a count is needed, including
when a shift runs past the end of the string.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n a b c d i j s r q u v k h t : ℕ} {x y z w e : ℝ} {f g : ℕ → ℝ}

theorem Fast.pin_sum (hf : Fast p f) (hp : 24 ≤ p) (hb : b+1=a+p) :
    0 ≤ ∑ j ∈ range p, ∑ i ∈ range p, pin f b (a+j+1+i+1) := by
  have ht : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*(p:ℝ) by positivity)
  refine (mul_nonneg (curve_pair_nn hp) (hf.row.toStair.pin_nn b)).trans ?_
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hh := hf.pin_bound (show a+j+1+i+1 ≤ b+1+p by omega)
  have he : (b:ℝ)+1=(a:ℝ)+p := by exact_mod_cast hb
  rw [he] at hh
  push_cast at hh
  rw [show (a:ℝ)+p-((a:ℝ)+j+1+i+1) = (p:ℝ)-j-1-i-1 by ring] at hh
  exact hh

theorem Fast.pair (hf : Fast p f) (hp : 24 ≤ p) (a : ℕ) :
    roll p (roll p f) a*f (a+p+1) ≤ roll p (roll p f) (a+1)*f (a+p) := by
  let b := a+p-1
  have hb : b+1=a+p := by dsimp [b]; omega
  have hh := hf.pin_sum hp hb
  simp only [pin,hb,sum_sub_distrib,← sum_mul] at hh
  have he (j i : ℕ) : a+1+j+1+i+1 = a+j+1+i+1+1 := by omega
  simp only [roll,he]
  exact sub_nonneg.mp hh

end Patterns.Weighted.AxisFlow
