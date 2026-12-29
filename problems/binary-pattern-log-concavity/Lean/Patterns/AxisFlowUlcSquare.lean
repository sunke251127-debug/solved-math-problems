import Patterns.AxisFlowUlcBinomial

/-!
# A square identity at three consecutive orders

At each free length the quadratic form is
a single square. Summation against a nonnegative
row preserves its sign.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem pile_square (s t : ℕ) (x y : ℝ) :
    2*x*y*((s:ℝ)+1)*boxes 1 (s+1) 0 t ≤
      x^2*((s:ℝ)+1)*(((s:ℝ)+2)*boxes 1 (s+2) 0 t-boxes 1 (s+1) 0 t)+
        y^2*boxes 1 s 0 t := by
  have h₁ := pile_step s t
  have h₂ := pile_step (s+1) t
  rw [Nat.cast_succ] at h₂
  linarith only [mul_nonneg (sq_nonneg (x*((t:ℝ)+s+1)-y)) (boxes_nn 1 s 0 t),
    congrArg (fun a => x^2*((s:ℝ)+1)*a) h₂,
    congrArg (fun a => (x^2*((t:ℝ)+s+1)-2*x*y)*a) h₁]

theorem pile_form (hf : ∀ i, 0 ≤ f i) (s t : ℕ) (x y : ℝ) :
    2*x*y*((s:ℝ)+1)*hitPile f (s+1) t ≤
      x^2*((s:ℝ)+1)*(((s:ℝ)+2)*hitPile f (s+2) t-hitPile f (s+1) t)+
        y^2*hitPile f s t := by
  unfold hitPile convolve
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (pile_square s (t-i) x y) (hf i)]

theorem pile_cauchy (hf : ∀ i, 0 ≤ f i) (h : 0 < f 0) (s t : ℕ) :
    ((s:ℝ)+1)*hitPile f (s+1) t^2 ≤
      (((s:ℝ)+2)*hitPile f (s+2) t-hitPile f (s+1) t)*hitPile f s t := by
  have hp := pile_pos hf h s t
  apply le_of_mul_le_mul_left _ (show 0 < ((s:ℝ)+1)*hitPile f s t by positivity)
  linarith only [pile_form hf s t (hitPile f s t) (((s:ℝ)+1)*hitPile f (s+1) t)]

end Patterns.Weighted.AxisFlow
