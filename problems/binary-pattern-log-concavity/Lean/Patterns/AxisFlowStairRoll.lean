import Patterns.AxisFlowStair

/-!
# A moving sum of consecutive offsets

For an unchanged offset the argument consists of
all later single steps. Shifting the sum by one drops
the first step and adds just the last one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n a b c d i j s r q u v k h t : ℕ} {x y z w e : ℝ} {f g : ℕ → ℝ}

def roll (p : ℕ) (f : ℕ → ℝ) (a : ℕ) := ∑ j ∈ range p, f (a+j+1)

theorem roll_next (p a : ℕ) (f : ℕ → ℝ) :
    roll p f (a+1) = roll p f a - f (a+1) + f (a+p+1) := by
  have he (j : ℕ) : a+1+j+1=a+(j+1)+1 := by omega
  have hh := sum_range_sub (fun j => f (a+j+1)) p
  rw [sum_sub_distrib] at hh
  unfold roll
  simp only [he]
  linarith only [hh]

theorem Stair.roll_down (hf : Stair f) (p a : ℕ) : roll p f (a+1) ≤ roll p f a := by
  apply sum_le_sum
  intro j _
  rw [show a+1+j+1=a+j+1+1 by omega]
  exact hf.down _

theorem Stair.roll_left (hf : Stair f) (h : a ≤ b+1) (p : ℕ) :
    f a*roll p f (b+1) ≤ f (a+1)*roll p f b := by
  unfold roll
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  rw [show b+1+j+1=b+j+1+1 by omega]
  exact hf.cross (by omega)

theorem Stair.roll_right (hf : Stair f) (h : a+p ≤ b) :
    roll p f a*f (b+1) ≤ roll p f (a+1)*f b := by
  unfold roll
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro j hj
  have hh := mem_range.mp hj
  rw [show a+1+j+1=a+j+1+1 by omega]
  exact hf.cross (by omega)

end Patterns.Weighted.AxisFlow
