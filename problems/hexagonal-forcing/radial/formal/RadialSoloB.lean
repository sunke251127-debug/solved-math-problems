import RadialTrio
import RookOneB0Chart
import RookOneB1Chart

/-! Realize every mass assignment of single-terminal family B. -/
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

theorem makeB (p : From (84+35*n) 5 44 35 X) :
    ∃ A T, Report A (10+4*n) T ({X} : Multiset (Multiset ℕ)) := by
  obtain ⟨i,j,l,r,rfl⟩ := p
  cases i with
  | zero =>
    have a := RookOneB0.certified l j
    have s : RookOneB0.triples l j=
        ({triple (84+35*n) (5+35*0) (44+35*j) (35+35*l)} : Multiset (Multiset ℕ)) := by
      unfold RookOneB0.triples triple
      rw [show 40+35*l=84+35*n-(44+35*j) by omega,
        show 49+35*j=84+35*n-(35+35*l) by omega,
        show 79+35*l+35*j=84+35*n-(5+35*0) by omega]
      exact congrArg (fun M : Multiset ℕ => M ::ₘ (0 : Multiset (Multiset ℕ)))
        (by rw [trio_sum,trio_sum];ac_rfl : ({84+35*n-(44+35*j),84+35*n-(35+35*l),84+35*n-(5+35*0)} : Multiset ℕ)=
          {84+35*n-(5+35*0),84+35*n-(44+35*j),84+35*n-(35+35*l)})
    rw [s,show 10+4*(l+(j))=10+4*n by omega] at a
    exact ⟨_,_,a⟩
  | succ i =>
    have a := RookOneB1.certified i l j
    have s : RookOneB1.triples i l j=
        ({triple (84+35*n) (5+35*(i+1)) (44+35*j) (35+35*l)} : Multiset (Multiset ℕ)) := by
      unfold RookOneB1.triples triple
      rw [show 75+35*i+35*l=84+35*n-(44+35*j) by omega,
        show 79+35*l+35*j=84+35*n-(5+35*(i+1)) by omega,
        show 84+35*i+35*j=84+35*n-(35+35*l) by omega]
      exact congrArg (fun M : Multiset ℕ => M ::ₘ (0 : Multiset (Multiset ℕ)))
        (by rw [trio_sum,trio_sum];ac_rfl : ({84+35*n-(44+35*j),84+35*n-(5+35*(i+1)),84+35*n-(35+35*l)} : Multiset ℕ)=
          {84+35*n-(5+35*(i+1)),84+35*n-(44+35*j),84+35*n-(35+35*l)})
    rw [s,show 14+4*(i+(l+(j)))=10+4*n by omega] at a
    exact ⟨_,_,a⟩

end Radial
end Hex.Honey
