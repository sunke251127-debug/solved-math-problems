import Ascent.AnalyticRadius
import Ascent.Series

namespace Ascent

theorem egf_on_real_axis (r : ℝ) :
    AnalyticRadius.egf (r : ℂ) = ((∑' n : ℕ, egfCoeff n * r^n : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  simp [AnalyticRadius.egf,AnalyticRadius.egfCoeff,egfCoeff]

/-- The entire exponential generating function exceeds every finite-order
    bound arbitrarily far out on the positive real axis. -/
theorem complex_egf_infinite_order (R₀ C : ℝ) (D : ℕ) (hC : 0 ≤ C) :
    ∃ z : ℂ, R₀ ≤ ‖z‖ ∧ Real.exp (C * ‖z‖^D) < ‖AnalyticRadius.egf z‖ := by
  obtain ⟨r,hr,hpos,h⟩ := egf_infinite_order R₀ C D hC
  have hs : 0 ≤ ∑' n : ℕ, egfCoeff n * r^n := (Real.exp_pos _).le.trans h.le
  refine ⟨(r:ℂ),?_,?_⟩
  · simpa [Complex.norm_real,Real.norm_of_nonneg hpos.le] using hr
  · simpa only [egf_on_real_axis,Complex.norm_real,Real.norm_of_nonneg hpos.le,
      Real.norm_of_nonneg hs] using h

end Ascent
