import JointLawAll
import LowJoint
import Complete5

/-! All residues, including the small systems. -/
namespace Hex.Honey
open Finset Charge Grow
open scoped Classical
set_option autoImplicit false
variable {k n r : ℕ}
variable (C : World.HeavyTables) (T : World.DefectTables) (s : SingleSix)

include C T in
theorem jointN_lower_of (hk : 7≤k) :
    familyCount ((k-3)%4) ((k-3)/4) ≤ jointN k :=
  (same_joint_of C T hk).joint

include C T s

theorem J_all_of (hk : 4≤k) :
    J k=2^((k-3)%4)*total ((k-3)/4) := by
  by_cases h : 7≤k
  · exact J_large_of C T h
  rcases (show k=4 ∨ k=5 ∨ k=6 by omega) with rfl|rfl|rfl
  · exact first_J.2.2.2.trans (by decide +kernel)
  · exact complete5.2.1.trans (by decide +kernel)
  exact (J_six_of s).trans (by decide +kernel)

theorem J_sequence_of (hk : 4≤k) :
    J (k+8)+256*J k=416*J (k+4) := by
  rw [J_all_of C T s (by omega),J_all_of C T s hk,J_all_of C T s (by omega),
    show (k+8-3)%4=(k-3)%4 by omega, show (k+4-3)%4=(k-3)%4 by omega,
    show (k+8-3)/4=(k-3)/4+2 by omega, show (k+4-3)/4=(k-3)/4+1 by omega]
  rw [mul_left_comm 256,← mul_add,next_total,mul_left_comm]

theorem J_shift_of (hk : 4≤k) (h : (k-3)%4<3) : J (k+1)=2*J k := by
  rw [J_all_of C T s (by omega),J_all_of C T s hk,
    show (k+1-3)%4=(k-3)%4+1 by omega,show (k+1-3)/4=(k-3)/4 by omega,pow_succ]
  ring

end Hex.Honey
