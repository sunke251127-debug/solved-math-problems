import BoughRange
import TwigSelect

/-! A second collection of simultaneous reservations for larger root sizes. -/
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
def Alternative (n x y z : ℕ) :=
  ∀ A ∈ Radial.selected x, ∀ B ∈ Radial.selected y, ∀ C ∈ Radial.selected (x+y), ∀ D ∈ Radial.selected z, ∀ E ∈ Radial.selected (x+z),
    Produced n x y z ((↑A : Multiset ℕ)+(↑B+(↑C+(↑D+↑E))))

def shortList (x y z : ℕ) :=
  (Radial.selected x).flatMap fun A =>
  (Radial.selected y).flatMap fun B =>
  (Radial.selected (x+y)).flatMap fun C =>
  (Radial.selected z).flatMap fun D =>
  (Radial.selected (x+z)).map fun E =>
    A++(B++(C++(D++E)))

theorem two_extras {L : List ℕ} (s : Alternative n x y z) (t : Alternative n x z y)
    (h : L ∈ shortList x y z) :
    Produced n x y z (↑L) ∧ Produced n x z y (↑L) := by
  obtain ⟨A,a,r⟩ := List.mem_flatMap.mp h
  obtain ⟨B,b,r⟩ := List.mem_flatMap.mp r
  obtain ⟨C,c,r⟩ := List.mem_flatMap.mp r
  obtain ⟨D,d,r⟩ := List.mem_flatMap.mp r
  obtain ⟨E,e,rfl⟩ := List.mem_map.mp r
  refine ⟨s A a B b C c D d E e,?_⟩
  have w := t A a D d E e B b C c
  have g : (↑(A++(B++(C++(D++E)))) : Multiset ℕ)=
      (↑A : Multiset ℕ)+(↑D+(↑E+(↑B+↑C))) := by
    change (↑A : Multiset ℕ)+(↑B+(↑C+(↑D+↑E)))=_
    ac_rfl
  rw [g]
  exact w

structure Supply (n x y z : ℕ) (Q : List (List ℕ)) (d : ℕ) : Prop where
  valid : Shores.Five.Valid x y z
  order : n=total x y z
  first : Alternative n x y z
  second : Alternative n x z y
  given : ∀ L ∈ Q, L ∈ shortList x y z
  distinct : (Q.map (sampleKey d)).Nodup

variable {Q : List (List ℕ)} {d : ℕ}

theorem Supply.fiber (h : Supply n x y z Q d) :
    (samples n x y z Q).toFinset ⊆ Forests.fiber n (Shores.Five.trace (cells n) x y z) := by
  intro T m
  obtain ⟨L,g,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  obtain ⟨s,t⟩ := two_extras h.first h.second (h.given L g)
  exact fiber_in.mpr (paired h.valid h.order s t)

theorem Supply.included (h : Supply n x y z Q d) :
    (samples n x y z Q).toFinset ⊆ census n :=
  samples_in h.valid h.order fun L r => two_extras h.first h.second (h.given L r)

theorem Supply.apart {P : List (List ℕ)} {e : ℕ}
    (a : Supply n x y z Q d) (b : Enough n u v w P e)
    (q : ¬(x=u ∧ y=v ∧ z=w)) :
    Disjoint (samples n x y z Q).toFinset (samples n u v w P).toFinset := by
  refine (fiber_disjoint n ?_).mono a.fiber b.fiber
  intro g
  exact q (Shores.Five.recovered a.valid b.valid (a.order.symm.trans b.order)
    (congrArg cells a.order) g)

theorem Supply.together {P : List (List ℕ)} {e : ℕ}
    (a : Supply n x y z Q d) (b : Enough n u v w P e)
    (q : ¬(x=u ∧ y=v ∧ z=w)) :
    Q.length+P.length≤(census n).card := by
  have g := card_le_card (union_subset a.included b.included)
  rw [card_union_of_disjoint (a.apart b q),samples_count a.distinct,samples_count b.distinct] at g
  exact g

end Forests
end Hex.Honey
