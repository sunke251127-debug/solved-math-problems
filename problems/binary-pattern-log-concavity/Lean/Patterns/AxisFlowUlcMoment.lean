import Patterns.AxisFlowUlcTwice

/-!
# A first moment on the rising half of the correction

Summing the weighted cubic coefficients telescopes to a fifth
binomial coefficient. The polynomial estimate uses the gap between
two consecutive integers. It includes the zero moment at width two.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem wedge_moment (d : ℕ) :
    (∑ i ∈ range (d+1), (i:ℝ)*hitWedge d i) = 4*((d+4).choose 5:ℝ) := by
  have he (b : ℕ) :
      (∑ i ∈ range (b+1), (i:ℝ)*((i+3).choose 3:ℝ)) = 4*((b+4).choose 5:ℝ) := by
    induction b with
    | zero => simp [Nat.choose_eq_zero_of_lt (by decide : 4 < 5)]
    | succ b ih =>
      rw [sum_range_succ _ (b+1),ih,show b+1+4=b+4+1 by omega,
        Nat.choose_succ_succ' (b+4) 4,Nat.cast_add ((b+4).choose 4),show b+1+3=b+4 by omega,
        hit_choose_step (b+4) 3]
      push_cast
      ring
  rw [← he]
  apply sum_congr rfl
  intro i hi
  rw [hitWedge,if_pos (by have := mem_range.mp hi; omega)]

theorem hit_quintic (n : ℕ) :
    (n.choose 5:ℝ) = (n:ℝ)*(n-1:ℝ)*(n-2:ℝ)*(n-3:ℝ)*(n-4:ℝ)/120 := by
  rw [hit_choose_step n 4,hit_choose_step n 3,hit_cubic]
  push_cast
  ring

theorem wedge_floor (d : ℕ) :
    28/75*((d:ℝ)+2)^2*(d:ℝ)^2 ≤ ∑ i ∈ range (d+1), (i:ℝ)*hitWedge d i := by
  have hn := Nat.cast_nonneg (α:=ℝ) d
  have hc : 0 ≤ ((d:ℝ)-3)*(5*(d:ℝ)^2-d-20) := by
    rcases le_or_gt d 2 with hl|hl
    · have he : (d:ℝ) ≤ 2 := by exact_mod_cast hl
      apply mul_nonneg_of_nonpos_of_nonpos <;> nlinarith
    have he : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
    apply mul_nonneg <;> nlinarith
  rw [wedge_moment,hit_quintic]
  push_cast
  linarith only [mul_nonneg (show 0 ≤ (d:ℝ)*((d:ℝ)+2) by positivity) hc]

end Patterns.Weighted.AxisFlow
