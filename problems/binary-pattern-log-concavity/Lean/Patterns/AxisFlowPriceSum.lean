import Patterns.AxisFlowMovePrice

/-!
# Summing shifted products without a support-size penalty

Each shift of the dimer indices occurs at most
once. Extend the central rows by one zero to the
right and by a zero at the missing predecessor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p k s n a b i j q w u v t d r : ℕ} {z : ℝ} {A B X : ℝ} {f g : ℕ → ℝ}

theorem prior_sum (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    ∑ i ∈ range (n+1), prior f i ≤ ∑ i ∈ range (n+1), f i := by
  rw [sum_range_succ',sum_range_succ f]
  simp only [prior,add_zero]
  exact le_add_of_nonneg_right (hf n)

theorem next_sum (hf : ∀ i, 0 ≤ f i) (hn : f (n+1)=0) :
    ∑ i ∈ range (n+1), f (i+1) ≤ ∑ i ∈ range (n+1), f i := by
  have he := sum_range_succ' f (n+1)
  rw [sum_range_succ f (n+1),hn,add_zero] at he
  linarith only [he,hf 0]

theorem product_sum (c : ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), c*(f i*g j)) =
    c*((∑ i ∈ range (n+1), f i)*(∑ j ∈ range (n+1), g j)) := by
  simp only [← mul_sum,← sum_mul]

theorem price_sum (hx : 0 ≤ X) (hz : 0 ≤ z)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf' : f (n+1)=0) (hg' : g (n+1)=0) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), movePrice X z f g i j) ≤
    (174*X+19*z)*((∑ i ∈ range (n+1), f i)*(∑ j ∈ range (n+1), g j)) := by
  simp only [movePrice,sum_add_distrib]
  rw [product_sum,product_sum _ (fun i => f (i+1)) (prior g),
    product_sum _ (prior f) (fun j => g (j+1)),product_sum,product_sum]
  have hp := prior_sum hf n
  have hq := prior_sum hg n
  have hr := next_sum hf hf'
  have hs := next_sum hg hg'
  have ha := sum_nonneg (s:=range (n+1)) (fun i _ => hf i)
  have hb := sum_nonneg (s:=range (n+1)) (fun j _ => hg j)
  have h₁ := mul_le_mul hr hq (sum_nonneg fun j _ => prior_nn hg j) ha
  have h₂ := mul_le_mul hp hs (sum_nonneg fun j _ => hg (j+1)) ha
  have h₃ := mul_le_mul_of_nonneg_left hq ha
  have h₄ := mul_le_mul_of_nonneg_right hp hb
  linarith only [mul_le_mul_of_nonneg_left h₁ hx,mul_le_mul_of_nonneg_left h₂ hx,
    mul_le_mul_of_nonneg_left h₃ hz,mul_le_mul_of_nonneg_left h₄ hz]

end Patterns.Weighted.AxisFlow
