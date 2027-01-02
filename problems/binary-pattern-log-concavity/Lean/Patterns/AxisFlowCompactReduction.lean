import Patterns.AxisFlowCompactExclude
import Patterns.AxisFlowOnlyShortRows

/-!
# Which cutoffs still require a proof

This is a two-way reduction of the original universal
statement. The lower-cutoff branch still ranges over
all positive starting widths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch

variable {P K k p n j r s : ℕ} {c : Center} {x y z t a b d e f g m u v w : ℝ}

theorem universal_cutoffs : FiniteAxis.Universal ↔
    (∀ P K : ℕ, 1 ≤ P → 1 ≤ K → K < 1000000000000000000 → AtMostTwo (valid P K)) ∧
    (∀ P K : ℕ, 18 ≤ P → P ≤ 54 → 1000000000000000000 ≤ K →
      (K:ℝ) < Real.exp 129 → AtMostTwo (valid P K)) := by
  constructor
  · intro h
    exact ⟨fun P K hp hk _ => h P K hp hk,fun P K hp _ hk _ => h P K (by omega) (by omega)⟩
  rintro ⟨h₁,h₂⟩ P K hp hk
  rcases lt_or_ge K 1000000000000000000 with hl|hl
  · exact h₁ P K hp hk hl
  by_cases hs : P ≤ 17 ∨ 55 ≤ P ∨ Real.exp 129 ≤ (K:ℝ)
  · exact compact_cutoff hp hl hs
  have ha : ¬P ≤ 17 := fun h => hs (.inl h)
  have hb : ¬55 ≤ P := fun h => hs (.inr (.inl h))
  have hc : (K:ℝ) < Real.exp 129 := lt_of_not_ge fun h => hs (.inr (.inr h))
  exact h₂ P K (by omega) (by omega) hl hc

end Patterns.Weighted.AxisFlow
