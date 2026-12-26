import Patterns.FiniteAxisCompact

/-!
# A two-length criterion with no tail hypotheses

Use the same M as the weight horizon and the length bound on the
two failures. If the axis has a third component, for all large M
these failures survive every increase of the other length bound.
If the axis has at most two components, for every M all sufficiently
large comparison lengths N rule out interlacing.
-/

noncomputable section
namespace Patterns.Weighted.FiniteAxis
open Axis Joint LocalAxis Set Filter Topology

variable {P K M N : ℕ} {U : ℝ}

theorem clears (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : AtMostTwo (valid P K))
    (M : ℕ) (U : ℝ) : ∀ᶠ N in atTop, ¬Mixed P K M N U := by
  obtain ⟨f,hf⟩ := probes hp hk M
  let A := negative P K M f
  let B (N : ℕ) := positive P K N U
  have hA : A.Finite := negative_finite hp hk M f
  have hh : ∀ᶠ N in atTop, ∀ a ∈ A, ∀ c ∈ A, ∀ b ∈ B N, ∀ d ∈ B N,
      ¬(a < b ∧ b < c ∧ c < d) :=
    (eventually_all_finite hA).mpr fun _ ha => (eventually_all_finite hA).mpr
      fun _ hc => certified_pair hp hk hf hs ha hc U
  filter_upwards [eventually_ge_atTop M,hh] with N hl he h
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hx⟩ := (sample_iff hp hk hl hf).mp h
  exact he a ha c hc b hb d hd hx

theorem persists (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : ¬AtMostTwo (valid P K)) :
    ∀ᶠ M : ℕ in atTop, ∀ N, Mixed P K M N M := by
  rw [valid_shape_iff hp hk,not_not] at hs
  obtain ⟨a,b,c,d,i,j,ha,hab,hbc,hcd,hi,hi',hi'',hb,hj,hj',hj'',hd⟩ := hs
  obtain ⟨L,hL⟩ := exists_nat_ge d
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop i.n,eventually_ge_atTop j.n]
    with M hl hm hm' N
  refine ⟨a,b,c,d,ha,hab,hbc,hcd,hL.trans (Nat.cast_le.mpr hl),
    ⟨i,hm,hi,hi',hi''⟩,?_,⟨j,hm',hj,hj',hj''⟩,?_⟩
  · rintro ⟨_,_,hf⟩
    exact invalid hp hk hf hb
  rintro ⟨_,_,hf⟩
  exact invalid hp hk hf hd

theorem criterion (hp : 1 ≤ P) (hk : 1 ≤ K) :
    AtMostTwo (valid P K) ↔ ∀ M : ℕ, ∃ N ≥ M, ¬Mixed P K M N M := by
  constructor
  · intro hs M
    exact ((eventually_ge_atTop M).and (clears hp hk hs M M)).exists
  intro h
  by_contra hs
  obtain ⟨M,hm⟩ := (persists hp hk hs).exists
  obtain ⟨N,_,hn⟩ := h M
  exact hn (hm N)

theorem finite_criterion (hp : 1 ≤ P) (hk : 1 ≤ K) :
    AtMostTwo (valid P K) ↔ ∀ M : ℕ, ∀ f : ℝ → ℚ,
      (∀ t ∈ cuts P K M, Probe P K M t (f t)) →
      ∃ N ≥ M, ¬interlaces (negative P K M f) (positive P K N M) := by
  rw [criterion hp hk]
  constructor
  · intro h M f hf
    obtain ⟨N,hl,hn⟩ := h M
    exact ⟨N,hl,mt (sample_iff hp hk hl hf).mpr hn⟩
  intro h M
  obtain ⟨f,hf⟩ := probes hp hk M
  obtain ⟨N,hl,hn⟩ := h M f hf
  exact ⟨N,hl,mt (sample_iff hp hk hl hf).mp hn⟩

theorem obstruction (hp : 1 ≤ P) (hk : 1 ≤ K) :
    ¬AtMostTwo (valid P K) ↔ ∃ M : ℕ, ∀ N ≥ M, Mixed P K M N M := by
  rw [criterion hp hk]
  push Not
  rfl

end Patterns.Weighted.FiniteAxis
