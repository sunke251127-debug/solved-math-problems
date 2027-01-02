import Patterns.AxisBandTriple
import Patterns.FiniteAxisUniversal

/-!
# The all-parameter target in terms of one-sided minimizers

Both directions keep the literal set of unrestricted successes.
The equivalence needs neither stabilization in score nor attainment
of the unrestricted infimum at any prescribed boundary.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Filter

variable {P K J : ℕ}

theorem universal : FiniteAxis.Universal ↔
    ∀ P K : ℕ, 1 ≤ P → 1 ≤ K → ∀ b ∈ valid P K, ∀ d ∈ valid P K,
      ∃ᶠ J in atTop, ¬Triple P K J b d :=
  ⟨fun h P K hp hk => (shape hp hk).mp (h P K hp hk),
    fun h P K hp hk => (shape hp hk).mpr (h P K hp hk)⟩

theorem criterion (hp : 1 ≤ P) (hk : 1 ≤ K) :
    AtMostTwo (valid P K) ↔
      ∀ J ≥ firstOddAtLeast K, ∀ b ∈ valid P K, ∀ d ∈ valid P K,
        ¬Triple P K J b d := by
  constructor
  · exact fun hs _ _ _ hb _ hd h => h.obstruction hp hk hb hd hs
  intro h
  apply (shape hp hk).mpr
  intro b hb d hd
  exact ((eventually_ge_atTop (firstOddAtLeast K)).mono fun J hj =>
    h J hj b hb d hd).frequently

/-- No singleton component is discarded when the two edges coincide. -/
theorem singleton (hp : 1 ≤ P) (hk : 1 ≤ K)
    {t w d : ℝ} {i m l : Center} (ht : t ∈ valid P K) (hd : d ∈ valid P K)
    (htw : t < w) (hwd : w ≤ d)
    (hi : Edge P K J .left t i) (hm : Edge P K J .right t m)
    (hl : Edge P K J .left w l) : ¬AtMostTwo (valid P K) :=
  Triple.obstruction (J:=J) ⟨t,t,w,i,m,l,le_rfl,le_rfl,htw,hwd,hi,hm,hl⟩ hp hk ht hd

end Patterns.Weighted.AxisBand
