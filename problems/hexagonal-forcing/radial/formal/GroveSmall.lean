import GroveCounts
import FanChoices

/-! Two and only two ungrouped tables can give rise to a grouping conflict at the very first order. One entry distinguishes them. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
variable {U L : Multiset ℕ} {K : Rows} {j : ℕ}

theorem catalogue9 : (catalogue 9).length=2 := by decide +kernel

theorem census38 : census 9=family 9 1 1 2 := by
  apply census_witness
  · intro T t
    exact ⟨_,family_in (by unfold Shores.Five.Valid;decide : Shores.Five.Valid 1 1 2) rfl t⟩
  rw [family_size,catalogue9]

theorem count38 : (census 9).card=2 := by rw [census38,family_size]

theorem exactly38 :
    (∃ Z, AmbiguousRecord 38 Z T) ↔
    T=choice 329 1 1 2 0 ∨ T=choice 329 1 1 2 1 := by
  change Mixed 9 T ↔ _
  rw [← census_in,census38,family,mem_image]
  constructor
  · rintro ⟨v,g,rfl⟩
    have h := mem_range.mp g
    have : v=0 ∨ v=1 := by omega
    rcases this with rfl|rfl
    · exact Or.inl rfl
    exact Or.inr rfl
  rintro (rfl|rfl)
  · exact ⟨0,by decide,rfl⟩
  exact ⟨1,by decide,rfl⟩

theorem mark38 (p : ∃ Z, AmbiguousRecord 38 Z T) :
    (T=choice 329 1 1 2 0 ∧ Radial.query 59 T=3) ∨
    (T=choice 329 1 1 2 1 ∧ Radial.query 59 T=2) := by
  rcases exactly38.mp p with rfl|rfl
  · refine Or.inl ⟨rfl,?_⟩
    change Radial.query (22+35*1+2) (choice (cells 9) 1 1 2 0)=3
    rw [query_shift]
    decide +kernel
  refine Or.inr ⟨rfl,?_⟩
  change Radial.query (22+35*1+2) (choice (cells 9) 1 1 2 1)=2
  rw [query_shift]
  decide +kernel

end Forests
end Hex.Honey
