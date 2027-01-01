import RadialSole
import RadialSoloA
import RadialSoloB
import RadialSoloC
import RadialSoloD
import RadialSoloE

/-! Exactly count the distinct singleton groupings arising in optimal hexagonal systems. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
open Shores.Delta
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)} {h i j x y z u v w k n : ℕ} {D E : World}
open Shores.Single
variable {X : Multiset ℕ}

theorem first_real (a : X∈firstList n) : Occurs (9+4*n) {X} := by
  rcases first_mem.mp a with ⟨_,p⟩|⟨e,_⟩
  · obtain ⟨A,T,f⟩ := makeA p
    exact f.occurs
  contradiction

theorem second_real (a : X∈secondList n) : Occurs (10+4*n) {X} := by
  rcases second_mem.mp a with ⟨e,_⟩|⟨_,p|p|p|p⟩
  · contradiction
  · obtain ⟨A,T,f⟩ := makeD p
    exact f.occurs
  · obtain ⟨A,T,f⟩ := makeE p
    exact f.occurs
  · obtain ⟨A,T,f⟩ := makeB p
    exact f.occurs
  obtain ⟨A,T,f⟩ := makeC p
  exact f.occurs

theorem sole_iff (d : 1≤k) : Occurs k {X} ↔
    (∃ n, k=9+4*n ∧ X∈firstList n) ∨ (∃ n, k=10+4*n ∧ X∈secondList n) := by
  refine ⟨sole_bound d,?_⟩
  rintro (⟨n,rfl,a⟩|⟨n,rfl,a⟩)
  · exact first_real a
  exact second_real a

theorem single_totals (n : ℕ) :
    ((firstList n).card=(n+2)^2/4 ∧ ∀ X, X∈firstList n ↔ Occurs (9+4*n) {X}) ∧
    ((secondList n).card=(n+1)*(3*n+8)/2 ∧ ∀ X, X∈secondList n ↔ Occurs (10+4*n) {X}) := by
  refine ⟨⟨first_count n,fun X => ⟨first_real,?_⟩⟩,⟨second_count n,fun X => ⟨second_real,?_⟩⟩⟩
  · intro a
    rcases sole_bound (by omega) a with ⟨m,r,u⟩|⟨m,r,u⟩
    · rwa [show n=m by omega]
    omega
  intro a
  rcases sole_bound (by omega) a with ⟨m,r,u⟩|⟨m,r,u⟩
  · omega
  rwa [show n=m by omega]

end Radial
end Hex.Honey
