import BoughList62A
import BoughList62B
import BoughList62C
import BoughList66A
import BoughList66B
import GroveSum15
import GroveSum16

/-! Joint bounds, allowing for a gap in one of the parameter groups at each order. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
open Radial
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)}
  {h i j x y z u v w k n : ℕ} {D E : World}
theorem lower62 : 69≤(census 15).card := by
  obtain ⟨s,h⟩ := cert62B.together cert62C (by decide)
  have d := cert62A.apart cert62B (by decide)
  have e := cert62A.apart cert62C (by decide)
  have g := card_le_card (union_subset cert62A.included s)
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨d,e⟩),
    samples_count cert62A.distinct,h] at g
  exact g

theorem lower66 : 52≤(census 16).card :=
  cert66A.together cert66B (by decide)

theorem bounds62_66 :
    (69≤(census 15).card ∧ (census 15).card≤119) ∧
    (52≤(census 16).card ∧ (census 16).card≤79) :=
  ⟨⟨lower62,bound62⟩,⟨lower66,bound66⟩⟩

end Forests
end Hex.Honey
