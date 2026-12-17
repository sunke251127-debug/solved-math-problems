import Patterns.ConvBinomial
import Patterns.ConvPowerSharp

/-! Exact range of exponents for preservation of log-concavity relative
to powers of binomial weights. -/

noncomputable section
namespace Patterns.Conv

/-- All prescribed capacities, including rows whose support is strictly
smaller than the full interval of permitted scores. -/
theorem binomial_convolution_iff (α : ℝ) :
    (∀ (m n : ℕ) (a b : ℕ → ℝ), BinomialBound α m a → BinomialBound α n b →
      BinomialBound α (m+n) (convolve a b)) ↔ 0 ≤ α ∧ α ≤ 1 := by
  simp only [binomial_iff]
  change PowerClosed α α ↔ _
  rw [powerClosed_iff, and_self]

end Patterns.Conv
