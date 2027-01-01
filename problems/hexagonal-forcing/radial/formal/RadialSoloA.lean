import RadialTrio
import RookOneA0Chart
import RookOneA1Chart

/-! Realize every mass assignment of single-terminal family A. -/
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

theorem makeA (p : From (75+35*n) 5 35 35 X) :
    ∃ A T, Report A (9+4*n) T ({X} : Multiset (Multiset ℕ)) := by
  obtain ⟨i,j,l,r,rfl⟩ := p
  cases i with
  | zero =>
    have a := RookOneA0.certified l j
    have s : RookOneA0.triples l j=
        ({triple (75+35*n) (5+35*0) (35+35*j) (35+35*l)} : Multiset (Multiset ℕ)) := by
      unfold RookOneA0.triples triple
      rw [show 40+35*l=75+35*n-(35+35*j) by omega,
        show 40+35*j=75+35*n-(35+35*l) by omega,
        show 70+35*l+35*j=75+35*n-(5+35*0) by omega]
      exact congrArg (fun M : Multiset ℕ => M ::ₘ (0 : Multiset (Multiset ℕ)))
        (by rw [trio_sum,trio_sum];ac_rfl : ({75+35*n-(35+35*j),75+35*n-(35+35*l),75+35*n-(5+35*0)} : Multiset ℕ)=
          {75+35*n-(5+35*0),75+35*n-(35+35*j),75+35*n-(35+35*l)})
    rw [s,show 9+4*(l+(j))=9+4*n by omega] at a
    exact ⟨_,_,a⟩
  | succ i =>
    have a := RookOneA1.certified i l j
    have s : RookOneA1.triples i l j=
        ({triple (75+35*n) (5+35*(i+1)) (35+35*j) (35+35*l)} : Multiset (Multiset ℕ)) := by
      unfold RookOneA1.triples triple
      rw [show 70+35*l+35*j=75+35*n-(5+35*(i+1)) by omega,
        show 75+35*i+35*l=75+35*n-(35+35*j) by omega,
        show 75+35*i+35*j=75+35*n-(35+35*l) by omega]
      rfl
    rw [s,show 13+4*(i+(l+(j)))=9+4*n by omega] at a
    exact ⟨_,_,a⟩

end Radial
end Hex.Honey
