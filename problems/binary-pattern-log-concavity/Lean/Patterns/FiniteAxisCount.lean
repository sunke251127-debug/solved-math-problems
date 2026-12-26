import Patterns.FiniteAxisExact

/-!
# Count any finite number of returns

Taking N sufficiently large first and then M sufficiently large
recovers the number of genuine returns if finite. Infinitely many
returns force every proposed finite bound to fail. The order of
the two length bounds matters.
-/

noncomputable section
namespace Patterns.Weighted.FiniteAxis
open Axis Joint LocalAxis Set Filter

variable {P K : ℕ} {s : Set ℝ}

theorem capture (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : s.Finite)
    (he : s ⊆ returns (valid P K)) :
    ∀ᶠ M : ℕ in atTop, s ⊆ genuine P K M M := by
  have h : ∀ᶠ M : ℕ in atTop, ∀ t ∈ s, t ∈ genuine P K M M :=
    (eventually_all_finite hs).mpr fun _ ht => (genuine_iff hp hk).mp (he ht)
  exact h.mono fun _ hm _ ht => hm _ ht

theorem eventually_exact (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hs : (returns (valid P K)).Finite) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ N in atTop,
      (marks P K M N M).ncard = (returns (valid P K)).ncard := by
  filter_upwards [capture hp hk hs (Subset.refl _)] with M hm
  rw [Subset.antisymm hm (genuine_subset P K M M)]
  exact exact_count hp hk M M

theorem unbounded (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hs : (returns (valid P K)).Infinite) (r : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ N ≥ M, r ≤ (marks P K M N M).ncard := by
  obtain ⟨s,he,hf,hr⟩ := hs.exists_subset_ncard_eq r
  filter_upwards [capture hp hk hf he] with M hm N hl
  have h := genuine_finite_le hp hk hl M
  exact hr.ge.trans ((ncard_le_ncard hm h.1).trans h.2)

theorem count_all (hp : 1 ≤ P) (hk : 1 ≤ K) (r : ℕ) :
    ((returns (valid P K)).Finite ∧ (returns (valid P K)).ncard ≤ r) ↔
      ∀ M : ℕ, ∃ N ≥ M, (marks P K M N M).ncard ≤ r := by
  constructor
  · rintro ⟨hs,hl⟩ M
    obtain ⟨N,hn,he⟩ := ((eventually_ge_atTop M).and (exact_count hp hk M M)).exists
    exact ⟨N,hn,he.le.trans ((ncard_le_ncard (genuine_subset P K M M) hs).trans hl)⟩
  intro h
  have hs : (returns (valid P K)).Finite := by
    by_contra hi
    obtain ⟨M,hm⟩ := (unbounded hp hk hi (r+1)).exists
    obtain ⟨N,hn,he⟩ := h M
    exact (Nat.not_succ_le_self r) ((hm N hn).trans he)
  obtain ⟨M,hm⟩ := (capture hp hk hs (Subset.refl _)).exists
  obtain ⟨N,hn,he⟩ := h M
  have hh := genuine_finite_le hp hk hn M
  exact ⟨hs,(ncard_le_ncard hm hh.1).trans (hh.2.trans he)⟩

theorem initial_criterion (hp : 1 ≤ P) (hk : 1 ≤ K) :
    Initial (valid P K) ↔ ∀ M : ℕ, ∃ N ≥ M, marks P K M N M = ∅ := by
  rw [initial_iff (valid_closed hp hk) (fun _ hx => hx.1) (unit_valid hp hk)]
  constructor
  · intro hs M
    obtain ⟨N,hn,he⟩ := (count_all hp hk 0).mp (by simp [hs]) M
    exact ⟨N,hn,(ncard_eq_zero (marks_finite hp hk hn M)).mp (Nat.eq_zero_of_le_zero he)⟩
  intro h
  have hh := (count_all hp hk 0).mpr (by
    intro M
    obtain ⟨N,hn,he⟩ := h M
    exact ⟨N,hn,by simp [he]⟩)
  exact (ncard_eq_zero hh.1).mp (Nat.eq_zero_of_le_zero hh.2)

end Patterns.Weighted.FiniteAxis
