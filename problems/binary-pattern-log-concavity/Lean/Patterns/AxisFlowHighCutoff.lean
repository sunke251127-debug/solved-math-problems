import Patterns.AxisFlowHighMeans

/-!
# The two-interval bound at every starting width for large cutoffs

The only remaining obstruction at a large cutoff
would violate at least one of the two mean estimates.
Both have now been derived from the row hypotheses.
The cutoff in the equivalence restricts K alone.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

/-- The original unrestricted validity set at large score cutoffs. -/
theorem all_widths_cutoff (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K) :
    AtMostTwo (valid P K) := by
  by_contra hn
  obtain ⟨Z,m,p,n,r,s,H,hf⟩ := high_obstruction hp hk hn
  exact hf H.estimate

/-- The remaining task still quantifies over every positive starting width,
every score at least K, every word length and the entire weight axis. -/
theorem universal_below : FiniteAxis.Universal ↔
    ∀ P K : ℕ, 1 ≤ P → 1 ≤ K → K < 1000000000000000000 → AtMostTwo (valid P K) := by
  constructor
  · exact fun h P K hp hk _ => h P K hp hk
  intro h P K hp hk
  rcases lt_or_ge K 1000000000000000000 with hK|hK
  · exact h P K hp hk hK
  exact all_widths_cutoff hp hK

end Patterns.Weighted.AxisFlow
