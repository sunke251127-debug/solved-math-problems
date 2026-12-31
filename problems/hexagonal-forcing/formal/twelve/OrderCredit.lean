import PathStamp12

/-! Swapping the two marked sockets preserves the conditional central cost. The order of the two arm sizes is tracked separately. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B S T U W X Y : Finset Pt} {P Q R : Patch} {b c d : Bool}
variable {k : ℕ}

theorem Credit.reverse (u : Credit A S T b c k) : Credit A T S c b k := by
  obtain ⟨P,p,m,e,f,w,v,i⟩ := u.witness
  refine ⟨u.flat,u.two,u.one,u.rsub,u.lsub,u.separate.symm,P,p,m,f,e,v,w,?_⟩
  intro g h
  rw [union_comm,Nat.sub_sub,add_comm,← Nat.sub_sub]
  exact i g h

end Hex.Honey
