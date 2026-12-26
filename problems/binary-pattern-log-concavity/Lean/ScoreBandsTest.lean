import Patterns.LongPatternFull

/-! A band starting at an even score, an unbounded cap and both signs at a root. -/

open Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.LongPattern
open Patterns.Weighted.Joint Set Filter Topology

-- j = 5. The first retained odd score already suffices for sharpness.
example : ∃ N, ∀ z ∈ cap 2 4,
    ∃ y, IsGLB (scores 2 4 5 z) y ∧ IsLeast (candidates 2 4 5 N z) y :=
  global_minimum (by decide) (by decide) (by decide) (by decide)

-- All nonnegative weights are in this cap. Use an arbitrary bounded interval.
example (U : ℝ) : ∃ N, ∀ z ∈ Icc 0 U, Retains 7 4 6 N z := by
  obtain ⟨N,hN⟩ := compact (P:=7) (K:=4) (by decide) (by decide) 6
    (isCompact_Icc (a:=0) (b:=U))
  refine ⟨N,fun z hz => hN z hz ?_⟩
  rw [cap_unbounded (by decide) (by decide) (by decide)]
  exact hz.1

example : Pieces (fun z => z ∈ LongPattern.window 2 4 5) :=
  window_pieces (by decide) (by decide) (by decide) (by decide)

example : Stabilizes 2 4 univ ↔ ∃ N, LocalAxis.Table 2 4 N univ :=
  global_iff_table (by decide) (by decide) (by decide)

-- Distinct active equality weights can accumulate only at unbounded scores.
example (f : ℕ → ℝ) (g : ℕ → Center) {z : ℝ} (hf : Function.Injective f)
    (ht : Tendsto f atTop (𝓝 z)) (hv : ∀ i, f i ∈ valid 1 1)
    (hg : ∀ i, contact 1 1 (g i) (f i)) :
    Tendsto (fun i => (g i).k) atTop atTop :=
  score_diverges le_rfl le_rfl hf ht hv hg

example (c : Center) {z : ℝ} (hz : 0 ≤ z) (hc : c.fits 2 57) :
    ¬ Flat 2 57 c z :=
  fun h => h.excludes_certified (by decide) (by decide) hc hz
    (.inl (.inr (.inl ⟨rfl,by decide,by decide⟩)))

example (c : Center) {z : ℝ} (hz : 0 ≤ z) (hc : c.fits 2 58) :
    ¬ Flat 2 58 c z :=
  fun h => h.excludes_certified (by decide) (by decide) hc hz
    (.inr (.inr (.inl ⟨rfl,by decide,by decide⟩)))

-- Only the high-score input remains in this range.
example {P K : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : LocalAxis.ScoreTail P K 16) :
    ∃ J N, ∀ z ∈ Icc (0:ℝ) 16, z ∈ cap P K → FullList P K J N z := by
  apply full_small hp hk hs
  have h := le_max_left (16:ℝ) ((P:ℝ)+2)
  exact (show (16:ℝ)*16 ≤ 16^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) h 2)
