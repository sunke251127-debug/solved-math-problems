import Complete5
import Complete7
import CountSpectra

/-! Exact number of spectra and exact maximal equispectral families,
over all optimal hexagonal systems at each of the two parameters. -/
namespace Hex.Honey.Grow

theorem spectrum_counts : SpectrumCount 5 36 ∧ SpectrumCount 7 10 :=
  ⟨summary5.function_count cover5 limits5.1,summary7.function_count cover7 limits7.1⟩

theorem classes_at_mass {n : ℕ} (h : 0 < n) (m : ℕ) :
    (SameClass 5 n m ↔ ∃ u, (m,u) ∈ rows5 ∧ n ≤ u) ∧
    (SameClass 7 n m ↔ ∃ u, (m,u) ∈ rows7 ∧ n ≤ u) :=
  ⟨summary5.fixed_iff cover5 h,summary7.fixed_iff cover7 h⟩

theorem sharp_size {n m : ℕ} :
    (SameClass 5 n m → n ≤ 42) ∧ (SameClass 7 n m → n ≤ 28) := by
  by_cases h : 0 < n
  · constructor
    · intro v
      obtain ⟨u,a,b⟩ := summary5.fit cover5 h v
      exact b.trans (limits5.2.2.2.1 _ a).2.2.2
    intro v
    obtain ⟨u,a,b⟩ := summary7.fit cover7 h v
    exact b.trans (limits7.2.2.2.1 _ a).2.2.2
  omega

theorem sharp_mass (m : ℕ) :
    (SameClass 5 42 m ↔ m=1040 ∨ m=2516) ∧
    (SameClass 7 28 m ↔ m=65088) := by
  have a : ∀ p ∈ rows5, 42 ≤ p.2 → p.1=1040 ∨ p.1=2516 := by decide +kernel
  have b : ∀ p ∈ rows7, 28 ≤ p.2 → p.1=65088 := by decide +kernel
  constructor
  · constructor
    · intro v
      obtain ⟨u,e,d⟩ := summary5.fit cover5 (by decide) v
      exact a _ e d
    rintro (rfl|rfl) <;> exact summary5.family (by decide)
  constructor
  · intro v
    obtain ⟨u,e,d⟩ := summary7.fit cover7 (by decide) v
    exact b _ e d
  rintro rfl
  exact summary7.family (by decide)

end Hex.Honey.Grow