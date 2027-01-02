import Patterns.AxisFlowMoves

/-!
# Restoring nonnegative dimer weights

Sum a nonnegative allowance for each of the five
moves. Only the last two lose a dimer. No division
by the weight is needed at zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p k s n a b i j q w u v t d r : ℕ} {z : ℝ} {A B X : ℝ} {f g : ℕ → ℝ}

def dimerScale (p k : ℕ) : ℝ := 10*((k:ℝ)*p)^2

theorem dimerScale_nn (p k : ℕ) : 0 ≤ dimerScale p k := by unfold dimerScale; positivity

def movePrice (X z : ℝ) (f g : ℕ → ℝ) (i j : ℕ) :=
  64*X*(f i*g j) + 25*X*(f (i+1)*prior g j) + 85*X*(prior f i*g (j+1)) +
  18*z*(f i*prior g j) + z*(prior f i*g j)

def weigh (z : ℝ) (f : ℕ → ℝ) (i : ℕ) := z^i*f i

theorem weigh_nn (hz : 0 ≤ z) (hf : ∀ i, 0 ≤ f i) (i : ℕ) : 0 ≤ weigh z f i :=
  mul_nonneg (pow_nonneg hz _) (hf _)

theorem Moves.raw (h : Moves p k i j A f g) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    dimerScale p k*A ≤ movePrice (dimerScale p k) 1 f g i j := by
  have hx := dimerScale_nn p k
  have h₀ := mul_nonneg hx (mul_nonneg (hf i) (hg j))
  have h₁ := mul_nonneg hx (mul_nonneg (hf (i+1)) (prior_nn hg j))
  have h₂ := mul_nonneg hx (mul_nonneg (prior_nn hf i) (hg (j+1)))
  have h₃ := mul_nonneg (hf i) (prior_nn hg j)
  have h₄ := mul_nonneg (prior_nn hf i) (hg j)
  unfold movePrice
  rcases h with h|h|h|h|h
  · linarith only [mul_le_mul_of_nonneg_left h hx,h₁,h₂,h₃,h₄]
  · linarith only [mul_le_mul_of_nonneg_left h hx,h₀,h₂,h₃,h₄]
  · linarith only [mul_le_mul_of_nonneg_left h hx,h₀,h₁,h₃,h₄]
  · unfold dimerScale at *
    linarith only [h,h₀,h₁,h₂,h₄]
  unfold dimerScale at *
  linarith only [h,h₀,h₁,h₂,h₃]

theorem price_weigh (X z : ℝ) (f g : ℕ → ℝ) (i j : ℕ) :
    movePrice X z (weigh z f) (weigh z g) i j =
      z^i*z^j*movePrice X 1 f g i j := by
  cases i <;> cases j <;> simp only [movePrice,prior,weigh,pow_succ,pow_zero] <;> ring

theorem Moves.priced (h : Moves p k i j (A*B) f g) (hz : 0 ≤ z)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    dimerScale p k*((z^i*A)*(z^j*B)) ≤ movePrice (dimerScale p k) z (weigh z f) (weigh z g) i j := by
  rw [price_weigh]
  linarith only [mul_le_mul_of_nonneg_left (h.raw hf hg)
    (show 0 ≤ z^i*z^j by positivity)]

end Patterns.Weighted.AxisFlow
