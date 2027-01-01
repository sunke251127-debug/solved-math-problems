import BoughMenu
import GroveFibers

/-! Each verified list lies inside a single complementary excess class. Distinct admissible triples never interfere. -/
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
variable {Q P : List (List ℕ)} {d e : ℕ}

theorem Enough.fiber (h : Enough n x y z Q d) :
    (samples n x y z Q).toFinset ⊆ Forests.fiber n (Shores.Five.trace (cells n) x y z) := by
  intro T m
  obtain ⟨L,g,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  obtain ⟨s,t⟩ := two_drawings h.first h.second (h.given L g)
  exact fiber_in.mpr (paired h.valid h.order s t)

theorem Enough.limit (h : Enough n x y z Q d) :
    Q.length≤(Forests.fiber n (Shores.Five.trace (cells n) x y z)).card :=
  (samples_count h.distinct n x y z).symm.trans_le (card_le_card h.fiber)

theorem Enough.apart (a : Enough n x y z Q d) (b : Enough n u v w P e)
    (q : ¬(x=u ∧ y=v ∧ z=w)) :
    Disjoint (samples n x y z Q).toFinset (samples n u v w P).toFinset := by
  refine (fiber_disjoint n ?_).mono a.fiber b.fiber
  intro g
  exact q (Shores.Five.recovered a.valid b.valid (a.order.symm.trans b.order)
    (congrArg cells a.order) g)

theorem Enough.together (a : Enough n x y z Q d) (b : Enough n u v w P e)
    (q : ¬(x=u ∧ y=v ∧ z=w)) :
    let A := (samples n x y z Q).toFinset ∪ (samples n u v w P).toFinset
    A ⊆ census n ∧ A.card=Q.length+P.length := by
  refine ⟨union_subset a.included b.included,?_⟩
  rw [card_union_of_disjoint (a.apart b q),samples_count a.distinct,samples_count b.distinct]

end Forests
end Hex.Honey
