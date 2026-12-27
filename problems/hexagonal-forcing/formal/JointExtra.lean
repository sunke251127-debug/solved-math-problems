import JointRegular
import JointTables
import RootDone

/-! Exact second minimum, including the initial value at k=4. -/
namespace Hex.Honey
open Finset Charge Grow
open scoped Classical
variable {n : ℕ}

theorem J_extra (n : ℕ) : J (4*n+4)=2*Charge.total n := by
  by_cases h : n=0
  · subst n
    exact first_J.2.2.2
  obtain ⟨A,a,g⟩ := J_spec (k:=4*n+4) (by omega)
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  obtain ⟨r,e,_⟩ := D.unique_gap a
  apply le_antisymm
  · have u := Charge.J_upper (r:=1) (by decide) n
    rw [Nat.add_comm (3+1),pow_one] at u
    exact u
  exact (D.one_mass (by omega) a e).1.trans g.le

theorem J_double (p : 0<n) : J (4*n+4)=2*J (4*n+3) := by
  rw [J_extra,J_regular p]

theorem J_extra_next (n : ℕ) :
    J (4*n+12)+256*J (4*n+4)=416*J (4*n+8) := by
  rw [show 4*n+12=4*(n+2)+4 by omega,show 4*n+8=4*(n+1)+4 by omega,
    J_extra,J_extra,J_extra]
  have := next_total n
  omega

theorem J_extra_values :
    J 8=53760 ∧ J 12=22331392 ∧ J 16=9276096512 ∧
    J 20=3853139312640 ∧ J 24=1600531273351168 ∧ J 28=664834606050050048 := by
  exact ⟨(J_extra 1).trans (by decide +kernel),(J_extra 2).trans (by decide +kernel),
    (J_extra 3).trans (by decide +kernel),(J_extra 4).trans (by decide +kernel),
    (J_extra 5).trans (by decide +kernel),(J_extra 6).trans (by decide +kernel)⟩

theorem same_extra (p : 0<n) :
    SameClass (4*n+4) (4*6^n) (J (4*n+4)) := by
  have z := same_spectrum (r:=1) (by decide) p
  rw [J_extra]
  rw [Nat.add_comm (3+1),pow_one] at z
  exact z

theorem extra_billion : H 48=416 ∧ SameClass 48 1451188224 (J 48) := by
  have z := same_extra (n:=11) (by decide)
  exact ⟨(main_result.2.2 48 (by decide)).1,z⟩

end Hex.Honey
