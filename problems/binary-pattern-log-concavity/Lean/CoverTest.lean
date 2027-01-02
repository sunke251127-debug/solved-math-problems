import Patterns.CoverAll

/-!
The first examples have no analytic tail hypotheses. In the last
two examples the extra hypotheses needed for all scores are visible.
-/

noncomputable section
open Patterns Patterns.Weighted Patterns.Weighted.Axis Filter Set
open scoped Topology

example : ContinuousOn (Cover.minimum 1 2 50) (Ici 0) :=
  Cover.band_continuous (by decide) (by decide) (by decide)

example : ∃ N, ∀ z : ℝ, 0 ≤ z → ∀ c : Center, CriticalOrder.bandBest 1 2 50 c z →
    c.n ≤ N ∨ (c.base=true ∧ c.start=true ∧ c.p=1 ∧ c.k=3) := by
  obtain ⟨N,hN⟩ := Cover.one_column (P:=1) (K:=2) (J:=50) (by decide) (by decide) (by decide)
  exact ⟨N,fun z hz c hc => (hN z hz c hc).imp_right fun h =>
    ⟨h.base,h.start,h.length,h.score⟩⟩

example : (Cover.Winners 7 6 100).Finite := by
  apply (Cover.winners_iff (by decide) (by decide) (by decide)).mpr
  intro h
  exact (show firstOddAtLeast 6 ≤ 7 by decide).not_gt
    (h.above (by decide) (by decide) (by decide))

example {t a : ℝ} (ht : 0 < t) (hr : firstCoeff 1 3 t = 0) (ha : t < a) :
    ∃ N, ∀ z : ℝ, 0 ≤ z → z ∉ Ioo t a → LastShift.Complete 1 2 50 N z :=
  Cover.off_right (by decide) (by decide) (by decide) ht hr ha

example {P K : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ K) (hr : LocalAxis.Rectangles P K) :
    ContinuousOn (fun z => sInf (values P K z)) (Ici 0) :=
  Cover.full_continuous hp hk (Cover.on_bounded_of_rectangles hp hk hr)

example (hb : Cover.OnBounded 1 2) (he : Recovery.Estimate 1 2) :
    ∃ J ≥ firstOddAtLeast 2, ∀ a : ℕ, ∃ N, ∀ z : ℝ, 0 ≤ z →
      IsGLB (values 1 2 z) (Cover.minimum 1 2 J z) ∧
      IsLeast (Cover.entries 1 2 J N a z) (Cover.minimum 1 2 J z) ∧
      ∀ c : Center, Joint.optimizer 1 2 c z → c ∈ Cover.kept 1 2 J N a :=
  Cover.envelope (by decide) (by decide) hb he
