import RadialTrio
import RookOneEChart

/-! Realize every mass assignment of single-terminal family E. -/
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

theorem makeE (p : From (84+35*n) 27 22 35 X) :
    ∃ A T, Report A (10+4*n) T ({X} : Multiset (Multiset ℕ)) := by
  obtain ⟨i,j,l,r,rfl⟩ := p
  have a := RookOneE.certified i j l
  have s : RookOneE.triples i j l=
      ({triple (84+35*n) (27+35*i) (22+35*j) (35+35*l)} : Multiset (Multiset ℕ)) := by
    unfold RookOneE.triples triple
    rw [show 49+35*i+35*j=84+35*n-(35+35*l) by omega,
      show 57+35*j+35*l=84+35*n-(27+35*i) by omega,
      show 62+35*i+35*l=84+35*n-(22+35*j) by omega]
    exact congrArg (fun M : Multiset ℕ => M ::ₘ (0 : Multiset (Multiset ℕ)))
      (by rw [trio_sum,trio_sum];ac_rfl : ({84+35*n-(35+35*l),84+35*n-(27+35*i),84+35*n-(22+35*j)} : Multiset ℕ)=
        {84+35*n-(27+35*i),84+35*n-(22+35*j),84+35*n-(35+35*l)})
  rw [s,show 10+4*(i+(j+(l)))=10+4*n by omega] at a
  exact ⟨_,_,a⟩

end Radial
end Hex.Honey
