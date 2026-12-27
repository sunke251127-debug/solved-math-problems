import Patterns.AxisFlowCeiling

/-!
# Unrestricted coordinates give a lower growth bound

Adding any nonnegative delay distribution preserves a
lower bound contributed by the unrestricted coordinates.
The statement is written without dividing by a coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p q s t u v n i j k a b d : ℕ} {f g : Coeffs} {L U : ℝ}

local infixr:67 " ⊛ " => convolve

def Floor (L : ℝ) (f : Coeffs) : Prop :=
  ∀ n : ℕ, ((n:ℝ)+1+L)*f n ≤ ((n:ℝ)+1)*f (n+1)

theorem Floor.mono (hf : Floor L f) (h : 0 ≤ L) (hf' : ∀ i, 0 ≤ f i) :
    Monotone f := by
  apply monotone_nat_of_le_succ
  intro n
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+1 by positivity)
  linarith only [hf n,mul_nonneg h (hf' n)]

theorem Floor.delay (hf : Floor L f) (h : 0 ≤ L)
    (hf' : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) : Floor L (g ⊛ f) := by
  intro n
  have hm := hf.mono h hf'
  simp only [convolve]
  rw [sum_range_succ _ (n+1),mul_add]
  have ht := mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)
    (mul_nonneg (hg (n+1)) (hf' (n+1-(n+1))))
  apply le_trans _ (le_add_of_nonneg_right ht)
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  have he : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hl := hf (n-i)
  have hu := mul_le_mul_of_nonneg_left (hm (Nat.le_succ (n-i))) (Nat.cast_nonneg (α:=ℝ) i)
  rw [Nat.cast_sub he] at hl
  rw [show n+1-i = n-i+1 by omega,mul_left_comm,mul_left_comm ((n:ℝ)+1)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hl,hu]) (hg i)

end Patterns.Weighted.AxisFlow
