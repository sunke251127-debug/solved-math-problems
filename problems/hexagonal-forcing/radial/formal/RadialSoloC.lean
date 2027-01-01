import RadialTrio
import RookOneC0Chart
import RookOneC1Chart

/-! Realize every mass assignment of single-terminal family C. -/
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

theorem makeC (p : From (84+35*n) 5 22 57 X) :
    ∃ A T, Report A (10+4*n) T ({X} : Multiset (Multiset ℕ)) := by
  obtain ⟨i,j,l,r,rfl⟩ := p
  cases i with
  | zero =>
    have a := RookOneC0.certified j l
    have s : RookOneC0.triples j l=
        ({triple (84+35*n) (5+35*0) (22+35*j) (57+35*l)} : Multiset (Multiset ℕ)) := by
      unfold RookOneC0.triples triple
      rw [show 27+35*j=84+35*n-(57+35*l) by omega,
        show 62+35*l=84+35*n-(22+35*j) by omega,
        show 79+35*j+35*l=84+35*n-(5+35*0) by omega]
      exact congrArg (fun M : Multiset ℕ => M ::ₘ (0 : Multiset (Multiset ℕ)))
        (by rw [trio_sum,trio_sum];ac_rfl : ({84+35*n-(57+35*l),84+35*n-(22+35*j),84+35*n-(5+35*0)} : Multiset ℕ)=
          {84+35*n-(5+35*0),84+35*n-(22+35*j),84+35*n-(57+35*l)})
    rw [s,show 10+4*(j+(l))=10+4*n by omega] at a
    exact ⟨_,_,a⟩
  | succ i =>
    have a := RookOneC1.certified i j l
    have s : RookOneC1.triples i j l=
        ({triple (84+35*n) (5+35*(i+1)) (22+35*j) (57+35*l)} : Multiset (Multiset ℕ)) := by
      unfold RookOneC1.triples triple
      rw [show 62+35*i+35*j=84+35*n-(57+35*l) by omega,
        show 79+35*j+35*l=84+35*n-(5+35*(i+1)) by omega,
        show 97+35*i+35*l=84+35*n-(22+35*j) by omega]
      exact congrArg (fun M : Multiset ℕ => M ::ₘ (0 : Multiset (Multiset ℕ)))
        (by rw [trio_sum,trio_sum];ac_rfl : ({84+35*n-(57+35*l),84+35*n-(5+35*(i+1)),84+35*n-(22+35*j)} : Multiset ℕ)=
          {84+35*n-(5+35*(i+1)),84+35*n-(22+35*j),84+35*n-(57+35*l)})
    rw [s,show 14+4*(i+(j+(l)))=10+4*n by omega] at a
    exact ⟨_,_,a⟩

end Radial
end Hex.Honey
