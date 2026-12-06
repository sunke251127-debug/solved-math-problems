import Patterns.OptimalBound
import Patterns.SharpWitness

namespace Patterns

/-- Ronova theorem. A real constant works in the strict uniform gap bound exactly when it is at most 8/9. -/
theorem ronova_theorem (c : ℝ) :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ (2*n-2)/3 →
      c * (wordCount n k : ℝ)^2 <
        ((k : ℝ) + 1) * ((wordCount n k : ℝ)^2 -
          (wordCount n (k-1) : ℝ) * (wordCount n (k+1) : ℝ))) ↔ c ≤ (8 : ℝ)/9 := by
  constructor
  · intro hall
    by_contra! hc
    obtain ⟨n, hn, hi, hbad⟩ := wordCount_larger_constant_fails c hc
    have hgood := hall n 1 hn (by decide) hi
    norm_num at hgood
    linarith
  · intro hc n k hn hk hi
    have hreal : 9 * ((k : ℝ) + 1) *
          ((wordCount n (k-1) : ℝ) * (wordCount n (k+1) : ℝ)) <
        (9 * (k : ℝ) + 1) * (wordCount n k : ℝ)^2 := by
      exact_mod_cast wordCount_optimal_bound n k hn hk hi
    have hscaled := mul_le_mul_of_nonneg_right hc (sq_nonneg (wordCount n k : ℝ))
    nlinarith only [hreal, hscaled]

alias wordCount_uniform_constant_iff := ronova_theorem

end Patterns
