import Patterns.AxisBandAll

/-! Regression tests for the literal, unrestricted two-interval target. -/

open Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.AxisBand
  Patterns.Weighted.LocalAxis Filter

variable {P K J : ℕ} {s : Side} {t w d : ℝ} {i m l : Center}

example (hp : 1 ≤ P) (hk : 1 ≤ K) (h : ¬AtMostTwo (valid P K)) :
    ∃ b ∈ valid P K, ∃ y ∈ valid P K, ∀ᶠ r in atTop, Triple P K r b y :=
  persist hp hk h

example (h : Edge P K J s t i) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    3 ≤ i.k ∧ i.k ≤ J ∧ 1 < t ∧ IsAlgebraic ℚ t ∧
      ∀ c : Center, c.fits P K → c.k ≤ J → 0 < c.row t c.k → i.gap t ≤ c.gap t := by
  refine ⟨h.score hp hk,h.2.1,(h.arithmetic hp hk).2,(h.arithmetic hp hk).1,?_⟩
  intro c hc hi hb
  exact h.best.2.2.2.2 ⟨c,hc,hi,hb,rfl⟩

example (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : t ∈ valid P K) (hd : d ∈ valid P K)
    (htw : t < w) (hwd : w ≤ d)
    (hi : Edge P K J .left t i) (hm : Edge P K J .right t m)
    (hl : Edge P K J .left w l) : ¬AtMostTwo (valid P K) :=
  AxisBand.singleton hp hk ht hd htw hwd hi hm hl
