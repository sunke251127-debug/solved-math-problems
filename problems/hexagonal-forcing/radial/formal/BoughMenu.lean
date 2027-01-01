import BoughKeys
import TwigMenu

/-! Combine five small root menus. Each order is a geometric assertion on all requested profiles, with no fixed embedding imposed on the two realizations. -/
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
def Provides (n x y z : ℕ) :=
  ∀ A ∈ menu x, ∀ B ∈ menu y, ∀ C ∈ menu (x+y), ∀ D ∈ menu z, ∀ E ∈ menu (x+z),
    Produced n x y z ((↑A : Multiset ℕ)+(↑B+(↑C+(↑D+↑E))))

def offersList (x y z : ℕ) :=
  (menu x).flatMap fun A =>
  (menu y).flatMap fun B =>
  (menu (x+y)).flatMap fun C =>
  (menu z).flatMap fun D =>
  (menu (x+z)).map fun E =>
    A++(B++(C++(D++E)))

theorem two_drawings {L : List ℕ} (s : Provides n x y z) (t : Provides n x z y)
    (h : L ∈ offersList x y z) :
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

structure Enough (n x y z : ℕ) (Q : List (List ℕ)) (d : ℕ) : Prop where
  valid : Shores.Five.Valid x y z
  order : n=total x y z
  first : Provides n x y z
  second : Provides n x z y
  given : ∀ L ∈ Q, L ∈ offersList x y z
  distinct : (Q.map (sampleKey d)).Nodup

variable {Q : List (List ℕ)} {d : ℕ}

theorem Enough.included (h : Enough n x y z Q d) :
    (samples n x y z Q).toFinset ⊆ census n :=
  samples_in h.valid h.order fun L r => two_drawings h.first h.second (h.given L r)

theorem Enough.complete (h : Enough n x y z Q d) (u : (census n).card≤Q.length) :
    census n=(samples n x y z Q).toFinset :=
  samples_complete h.valid h.order
    (fun L r => two_drawings h.first h.second (h.given L r)) h.distinct u

theorem Enough.exact (h : Enough n x y z Q d) (u : (census n).card≤Q.length) :
    (census n).card=Q.length := by
  rw [h.complete u,samples_count h.distinct]

end Forests
end Hex.Honey
