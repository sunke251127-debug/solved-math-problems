import Patterns

/-! Independent uses of the local and two-sided convolution results via
the public entry point. -/

open Patterns.Conv
noncomputable section

example : parallelSum (2/5) (1/3) = 2/11 := by norm_num [parallelSum]

-- A saturated coordinate forces the other one to supply the increment.
example (a b u v : ℕ → ℝ) (i j : ℕ) (h : a (i+1) = 0) :
    joint a b u v i j = v j := by simp [joint,h]

example (z : ℝ) :
    normRatio 1 (1+3) ≤ normRatio 1 1 * 0^2 + normRatio 1 3 * z^2 +
      2*(1-0)*(1-z) := by
  exact split_quadratic (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro; rfl) (by norm_num)

example (a b : ℕ → ℝ)
    (ha : TwoSided (1/2) 7 (8/9) (3/5) a)
    (hb : TwoSided (2/3) 5 (8/9) (3/5) b) :
    TwoSided (7/6) 12 (8/9) (3/5) (convolve a b) := by
  have h := ha.convolve hb
  norm_num at h
  exact h

example (a b : ℕ → ℝ) (m n : ℕ)
    (ha : BinomialBound (1/2) m a) (hb : BinomialBound (1/2) n b) :
    BinomialBound (1/2) (m+n) (convolve a b) :=
  (binomial_convolution_iff (1/2)).mpr (by norm_num) m n a b ha hb

example : PowerClosed (1/3) (3/4) := powerClosed_iff.mpr (by norm_num)

example : ¬ PowerClosed 1 (101/100) := by rw [powerClosed_iff]; norm_num

example : ¬ PowerClosed (-1/100) 1 := by rw [powerClosed_iff]; norm_num

example (α : ℝ) (h : 1 < α) :
    ¬ ∀ (m n : ℕ) (a b : ℕ → ℝ), BinomialBound α m a → BinomialBound α n b →
      BinomialBound α (m+n) (convolve a b) :=
  fun hall => h.not_ge ((binomial_convolution_iff α).mp hall).2
