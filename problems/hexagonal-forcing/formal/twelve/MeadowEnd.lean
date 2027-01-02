import MeadowGap
import MeadowBook0
import MeadowBook1
import MeadowBook2

/-! The three complete families for non-repeated queries and the exact limit on erasures and errors. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Meadow
open Panels Pollen Grow Grow.Saddle.Gauge
open Grow.Saddle.Gauge.Trellis (PossibleWord ambiguity differing)
variable {D E : World} {S : Finset ℕ} {n r e : ℕ}

theorem no_more (S : Finset ℕ) : ¬ Spare (Spare (Spare recovers)) S := by
  intro h
  have w := (spare_clauses test2 (by decide +kernel)).mp h
  obtain ⟨i,g,_⟩ := w [] (by decide +kernel)
  exact List.not_mem_nil g

theorem criterion :
    tolerates r e S ↔
      (r+2*e=0 ∧ Contained S wins0) ∨
      (r+2*e=1 ∧ Contained S wins1) ∨
      (r+2*e=2 ∧ Contained S wins2) := by
  rw [distance,← matches0.chosen,← matches1.chosen,← matches2.chosen,
    ← clear,← one,← two]
  constructor
  · intro h
    have l : r+2*e<3 := by
      by_contra! b
      exact no_more S (three.mp (fun _ _ x y t => b.trans_lt (h _ _ x y t)))
    have a : r+2*e=0 ∨ r+2*e=1 ∨ r+2*e=2 := by omega
    rcases a with m|m|m
    · exact Or.inl ⟨m,m ▸ h⟩
    · exact Or.inr (Or.inl ⟨m,m ▸ h⟩)
    · exact Or.inr (Or.inr ⟨m,m ▸ h⟩)
  rintro (⟨b,h⟩|⟨b,h⟩|⟨b,h⟩) <;> rwa [b]

end Books.Sections.Policy.Meadow
end Hex.Honey
