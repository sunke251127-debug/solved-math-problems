import Patterns.LocalApplications
import Patterns.LocalCount

/-! Degenerate returns, finite probes, true word-length bounds and escape. -/

open Patterns Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.Joint
open Patterns.Weighted.LocalAxis Set Filter Topology

-- An isolated right endpoint counts once. Clipping it off removes the return.
example : (2:ℝ) ∈ returns (Icc 0 1 ∪ ({2} : Set ℝ)) := by
  refine ⟨.inr rfl,1,zero_le_one,by norm_num,?_⟩
  rintro z hz (he|he)
  · exact hz.1.not_ge he.2
  exact hz.2.ne he

example : returns ((Icc 0 1 ∪ ({2} : Set ℝ)) ∩ Icc 0 1) = ∅ := by
  rw [clipped_returns]
  apply eq_empty_of_forall_notMem
  rintro _ ⟨⟨_,a,ha,hl,hg⟩,hx⟩
  obtain ⟨z,hz,hz'⟩ := exists_between hl
  exact hg ⟨hz,hz'⟩ (.inl ⟨ha.trans hz.le,hz'.le.trans hx.2⟩)

-- No contact before the shortest possible extra pattern.
example {P K : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ K) : cuts P K (P+1) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro t ht
  obtain ⟨c,⟨⟨hf,hn,hp',_⟩,_⟩,_⟩ := (cuts_iff hp hk).mp ht
  have := hf.1
  omega

-- Sample size after identifying all splits. No restriction on the cutoff.
example (P K : ℕ) : (tests P K 10).ncard ≤ 8000 := by
  simpa using test_count P K 10

example {N : ℕ} {t : ℝ} (h : t ∈ cuts 2 4 N) : (minpoly ℚ t).natDegree < N :=
  cuts_degree le_rfl (by decide) h

-- With one bounded-length table, both a finite test and a quartic count follow.
example {P K N : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ K) {U : ℝ} (hu : 1 ≤ U)
    (h : Table P K N (Icc 0 U)) :
    ∃ f : ℝ → ℚ, (∀ t ∈ cuts P K N, Probe P K N t (f t)) ∧
      (AtMostTwo (valid P K ∩ Icc 0 U) ↔ (marked P K N f ∩ Icc 0 U).ncard ≤ 1) ∧
      (returns (valid P K) ∩ Icc 0 U).ncard ≤ 24*N^3*(2*N+1) := by
  obtain ⟨f,hf⟩ := probes hp hk N
  exact ⟨f,hf,h.test hp hk hu hf,h.return_count hp hk⟩

-- First odd score strictly above P. No sign assumption on the second correction.
example {P K : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : P < firstOddAtLeast K)
    (hr : Rectangles P K) :
    ∃ N, Table P K N univ ∧ ∃ f : ℝ → ℚ, (∀ t ∈ cuts P K N, Probe P K N t (f t)) ∧
      (AtMostTwo (valid P K) ↔ (marked P K N f).ncard ≤ 1) := by
  obtain ⟨N,hN⟩ := (hr.detects hp hk).global hp hk hj
  obtain ⟨f,hf⟩ := probes hp hk N
  exact ⟨N,hN,f,hf,hN.full_test hp hk hf⟩

-- Near escape, a bound on improving observations controls every failure.
example {P K : ℕ} {t : ℝ} (ht : 1 ≤ t) (hr : Rectangles P K) (he : escapes P K t) :
    RightCover P K t ∧ Turning.Bounded P K t :=
  ⟨hr.right ht,hr.failures ht he⟩
