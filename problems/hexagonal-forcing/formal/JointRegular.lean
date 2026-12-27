import TreeMinimum
import Equispectral

/-! Exact second extremum in the residue class k=4n+3, n positive.
The value at k=3 is exceptional. -/
namespace Hex.Honey
open Finset Charge Grow
open scoped Classical
variable {n : ℕ}

theorem J_regular (p : 0<n) : J (4*n+3)=Charge.total n := by
  obtain ⟨A,a,g⟩ := J_spec (k:=4*n+3) (by omega)
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  apply le_antisymm
  · have u := Charge.J_upper (r:=0) (by decide) n
    rw [Nat.add_zero,Nat.add_comm (3:ℕ),pow_zero,one_mul] at u
    exact u
  exact (D.mass_regular p a).1.trans g.le

theorem J_next (p : 0<n) :
    J (4*n+11)+256*J (4*n+3)=416*J (4*n+7) := by
  rw [show 4*n+11=4*(n+2)+3 by omega,show 4*n+7=4*(n+1)+3 by omega,
    J_regular (by omega),J_regular p,J_regular (by omega)]
  exact next_total n

theorem J_values :
    J 7=26880 ∧ J 11=11165696 ∧ J 15=4638048256 ∧
    J 19=1926569656320 ∧ J 23=800265636675584 ∧ J 27=332417303025025024 := by
  exact ⟨(J_regular (n:=1) (by decide)).trans (by decide +kernel),
    (J_regular (n:=2) (by decide)).trans (by decide +kernel),
    (J_regular (n:=3) (by decide)).trans (by decide +kernel),
    (J_regular (n:=4) (by decide)).trans (by decide +kernel),
    (J_regular (n:=5) (by decide)).trans (by decide +kernel),
    (J_regular (n:=6) (by decide)).trans (by decide +kernel)⟩

theorem same_joint (p : 0<n) :
    SameClass (4*n+3) (familyCount 0 n) (J (4*n+3)) := by
  rw [J_regular p]
  have v := same_spectrum (r:=0) (by decide) p
  rwa [Nat.add_zero,Nat.add_comm (3:ℕ),pow_zero,one_mul] at v

theorem joint_billion :
    H 51=442 ∧ SameClass 51 4353556544 (J 51) := by
  have z := same_joint (n:=12) (by decide)
  rw [show familyCount 0 12=4353556544 by decide] at z
  exact ⟨(main_result.2.2 51 (by decide)).1,z⟩

end Hex.Honey
