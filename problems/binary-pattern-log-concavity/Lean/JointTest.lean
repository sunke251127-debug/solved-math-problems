import Patterns.JointExamples

/-! Local tests on the full family. The hypotheses of each reduction are explicit. -/

open Patterns Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.Joint
open Filter Set Topology

-- At fixed score and pattern, ties with the reference force direction IV.
example {Z : ℝ} (w : Family Z) (hz : 1 ≤ w.z)
    (hp : 2 ≤ w.a+w.b) {k : ℕ} (hk : 4 ≤ k)
    (he : column w.model (w.correction false) k = reference 2 4 w.z) :
    w.base = true ∧ w.start = true ∧ w.a+w.b = 2 ∧ k = 5 :=
  Joint.active w (by decide) (by decide) hp hk hz he

-- Both cutoffs have score 59. A single shortest witness works on a whole right interval.
example {K : ℕ} (hk : K = 58 ∨ K = 59) :
    ∃ t : ℝ, 0 < t ∧ firstCoeff 2 59 t = 0 ∧ IsAlgebraic ℚ t ∧ t ∉ valid 2 K ∧
      ∃ c, ∀ᶠ z in 𝓝[>] t, fails 2 K c z ∧ ∀ d, fails 2 K d z → c.n ≤ d.n := by
  obtain ⟨t,⟨ht,he,hv,hs,_⟩,_⟩ := negative_stable
    (P:=2) (K:=K) (by unfold Second.negativeCases; omega)
  rw [show firstOddAtLeast K = 59 by rcases hk with rfl|rfl <;> rfl] at he
  exact ⟨t,ht,he,Joint.algebraic (by decide) (by decide) ht he,hv,hs⟩

variable {P K N : ℕ} {t : ℝ} (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
  (he : firstCoeff P (firstOddAtLeast K) t = 0)

-- Every positive finite witness of length at most N lies in the certified finite box.
include hp hk in
example {c : Center} (hn : c.n ≤ N) (hf : fails P K c t) : c ∈ box P K N :=
  ⟨hf.1,hn,visible c hp hk hf.1 hf.2.1 hf.2.2.le,score_le c hf.2.1⟩

include hp hk in
example (N : ℕ) : Pieces (boundedFailure P K N) ∧ Pieces (boundedContact P K N) :=
  ⟨bounded_failure_pieces hp hk N,bounded_contact_pieces hp hk N⟩

include hp hk ht in
example (hv : t ∈ valid P K) (hf : ∃ᶠ z in 𝓝 t, z ∉ valid P K)
    (hl : LocalDetection P K t) (hne : firstCoeff P (firstOddAtLeast K) t ≠ 0) :
    IsAlgebraic ℚ t ∧ ∃ c, contact P K c t := by
  obtain ⟨ha,h⟩ := boundary_witness hp hk ht hv hf hl
  obtain ⟨c,hc,_⟩ := h.resolve_left hne
  exact ⟨ha,c,hc⟩

include hp hk ht he

example : stable P K t ∨ escapes P K t := root_dichotomy hp hk ht he

-- If every finite inequality is strict, no finite menu of real rational
-- formulas works, assuming only that a finite minimum is attained nearby.
example (hs : ∀ c : Center, c.fits P K → 0 < c.row t c.k → reference P K t < c.gap t)
    (ha : ∀ᶠ z in 𝓝[>] t, ∃ c, optimizer P K c z) : ¬FiniteFormulas P K t :=
  (escape_strict hp hk ht he hs).no_finite ht.le ha

-- With a cover and transverse contacts, fixed shortest length and
-- one rational optimum are equivalent. The two witnesses may differ.
example (hl : RightCover P K t) (hc : Transverse P K t) :
    FiniteFormulas P K t ↔ stable P K t :=
  (finite_iff_fixed hp hk ht he hl hc).trans (fixed_iff_stable hp hk ht he hl hc)

example (hl : RightCover P K t) (hc : Transverse P K t) :
    ¬FiniteFormulas P K t ↔ t ∈ valid P K ∧ ¬∃ c, downward P K c t :=
  infinite_iff hp hk ht he hl hc
