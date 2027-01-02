import Patterns.FiniteAxisPositions
import Patterns.FiniteAxisUniversal

/-!
Both directions of the finite criterion, the smaller parameter set,
and the positions of isolated returns. The tests are independent of
the external numerical certificates.
-/

open Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.LocalAxis
open Patterns.Weighted.FiniteAxis Set Filter

-- A single comparison length can cover all parameters.
example (h : Universal) (M : ℕ) :
    ∃ N ≥ M, ∀ p ∈ parameters M, (marks p.1 p.2 M N M).ncard ≤ 1 :=
  universal_counts.mp h M

-- Horizons need only be cofinal. Comparison lengths can depend on them.
example (h : ∀ L : ℕ, ∃ N, Cleared (2*L) N) : Universal := by
  apply cofinal.mpr
  intro L
  exact ⟨2*L,by omega,h L⟩

example (h : Cleared 70 85) : Cleared 17 110 := h.mono (by decide) (by decide)

-- The support cutoff at p=1 and its further reduction at p>=2.
example : limit 1 24 = 15 := by decide
example : limit 2 24 = 11 := by decide
example : limit 20 24 = 4 := by decide

example : (20,4) ∈ parameters 24 := by
  change 20 ∈ Icc (1 : ℕ) (24-2) ∧ 4 ∈ Icc (1 : ℕ) (limit 20 24)
  simp [limit]

example : (20,5) ∉ parameters 24 := by
  simp [parameters,limit]

-- Keep a passing singleton even if the open gaps have a shared endpoint.
example : interlaces ({2,4} : Set ℝ) {3,5} := by
  exact ⟨2,by simp,3,by simp,4,by simp,5,by simp,by norm_num⟩

example : (3:ℝ) ∈ selected ({2,4} : Set ℝ) {3,5} := by
  refine ⟨by simp,2,by simp,⟨by simp,by norm_num⟩,?_⟩
  rintro x ⟨h,_⟩
  simp at h
  rcases h with rfl|rfl <;> norm_num

example (P K : ℕ) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    Initial (valid P K) ↔ ∀ M : ℕ, ∃ N ≥ M, marks P K M N M = ∅ :=
  initial_criterion hp hk

example (P K : ℕ) (hp : 1 ≤ P) (hk : 1 ≤ K) (M : ℕ) (U : ℝ) :
    ∀ᶠ N in atTop, ∃ f : ℝ → ℝ, BijOn f (genuine P K M U) (marks P K M N U) ∧
      StrictMonoOn f (genuine P K M U) ∧
      ∀ t ∈ genuine P K M U, f t ∈ Ioc (t-1/1000) t :=
  positions hp hk M U (by norm_num)
