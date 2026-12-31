import FiveAlgebra
import OutpostLimit

/-! The arithmetic obstruction and interchange construction have the same parameter range. Here the assertion in the reverse direction is about measurement tables, independent of any assumption of realizability. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Five
open World Delta
variable {D E : World} {k h x y z n m u v w : ℕ}

def Possible (k : ℕ) (Z : Multiset ℕ) :=
  ∃ x y z, Valid x y z ∧ k=degree (total x y z) ∧ Z=trace (H k) x y z

theorem parameter (d : 1≤k) (a : Optimal D.A k) (b : Optimal E.A k)
    (g : SameSizes D E) (s : D.forkSizes≠E.forkSizes) :
    ∃ Z, Seen D.A Z ∧ Possible k Z := by
  obtain ⟨l,Z,f,i,j,t,a1,a2,a3,a4,n,q,o,h,tb⟩ := shape_of_failure d a b g s
  unfold Orders at l
  have v := a.2.2.2.trans (main_result.2.2 _ (by omega : 3≤k)).1
  let x := (i+j-t)/35
  let y := (t-j)/35
  let z := (t-i)/35
  have ix : 35*x=i+j-t := by unfold x;omega
  have iy : 35*y=t-j := by unfold y;omega
  have iz : 35*z=t-i := by unfold z;omega
  have e : 35*(x+y+z)=t := by omega
  refine ⟨Z,f,x,y,z,⟨by omega,by omega,by omega⟩,?_,?_⟩
  · unfold degree total
    omega
  rw [tb,trace,← a.2.2.2,e,iy,iz,show D.A.card-35*x=2*t+14 by omega]
  rfl

theorem parameters_iff : (∃ x y z, Valid x y z ∧ k=degree (total x y z)) ↔ Orders k := by
  unfold Orders degree total Valid
  constructor
  · rintro ⟨x,y,z,v,s⟩
    omega
  intro s
  by_cases a : k%8=6
  · exact ⟨1,1,2+(k-38)/8,⟨by decide,by decide,by omega⟩,by omega⟩
  exact ⟨2,1,2+(k-50)/8,⟨by decide,by decide,by omega⟩,by omega⟩

theorem examples (s : Orders k) :
    ∃ x y z, Valid x y z ∧ k=degree (total x y z) ∧
      measurements (H k) x y z=measurements (H k) x z y ∧
      signature (H k) x y z≠signature (H k) x z y := by
  obtain ⟨x,y,z,h,rfl⟩ := parameters_iff.mpr s
  exact ⟨x,y,z,h,rfl,table_swap ..,not_equal h (area (by unfold total;unfold Valid at h;omega))⟩

theorem parameters_unique (p : Valid x y z) (q : Valid u v w)
    (e : k=degree (total x y z)) (s : k=degree (total u v w))
    (f : trace (H k) x y z=trace (H k) u v w) : x=u ∧ y=v ∧ z=w := by
  apply recovered p q _ _ f
  · unfold degree at e s;omega
  rw [e]
  exact area (by unfold total;unfold Valid at p;omega)

end Shores.Five
end Hex.Honey
